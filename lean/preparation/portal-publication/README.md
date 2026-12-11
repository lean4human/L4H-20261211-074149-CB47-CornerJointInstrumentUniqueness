# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniqueness of the corner joint instrument for a noisy sharp meter and a depolarizing channel

## Original statement

    At the corner $(m_1,m_2)$, the joint instrument constructed in Equation Forty-Six of the paper is
    $$
    \begin{aligned}
    \overline{J}_x(\rho)=\frac{1}{d^2-1}\Bigg(&
      \frac{Q(x)\rho+\rho Q(x)-\rho}{d-2}\\
      &+\frac{\displaystyle\sum_{z\in\mathbb Z_d}\operatorname{tr}(\rho Q(z))Q(z)
           -d\operatorname{tr}(\rho Q(x))Q(x)}{(d-1)(d-2)}\\
      &+\frac{d}{d-1}\operatorname{tr}\bigl(\rho(I-Q(x))\bigr)I\Bigg).
    \end{aligned}
    $$
    
    For every $d\ge 3$ and every ordered orthonormal basis, is $\overline J$ the only joint instrument for $Q_{m_1}$ and $I_{m_2}$? Is it the only one within the class of Weyl-covariant joint instruments for those same marginals? In either class, uniqueness means equality of the outcome maps at every outcome and on every input matrix.

## Source or original work

    Claudio Carmeli, Teiko Heinosaari, and Alessandro Toigo, Postponing the choice: advantage of deferred measurements in quantum information processing, February 2025 preprint. The final paragraph of Section Five on page thirty-three asks about uniqueness. Equation Forty-Six on page twenty-four specifies the corner instrument.

## Definitions and assumptions

    Let $d\ge 3$ be any integer. Equip $\mathbb C^d$ with an arbitrary ordered orthonormal basis $(\varphi_x)_{x\in\mathbb Z_d}$. Write $Q(x)=|\varphi_x\rangle\langle\varphi_x|$, let $I$ denote the identity matrix, and write $\operatorname{tr}$ for the matrix trace. Outcome indices are added modulo $d$.
    
    For real $s,t$, the noisy meter and the depolarizing map are
    $$
    Q_s(x)=sQ(x)+(1-s)\frac{I}{d},\qquad
    I_t(\rho)=t\rho+(1-t)\operatorname{tr}(\rho)\frac{I}{d}.
    $$
    At the corner take $s=m_1=-1/(d-1)$ and $t=m_2=-1/(d^2-1)$.
    
    A joint instrument for these marginals is a family $(J_x)_{x\in\mathbb Z_d}$ of completely positive complex-linear maps from $M_d(\mathbb C)$ to itself such that, for every $\rho\in M_d(\mathbb C)$ and every $x\in\mathbb Z_d$,
    $$
    \sum_{z\in\mathbb Z_d} J_z(\rho)=I_{m_2}(\rho),\qquad
    \operatorname{tr}(J_x(\rho))=\operatorname{tr}(\rho Q_{m_1}(x)).
    $$
    
    Fix $\omega=\exp(2\pi\mathrm{i}/d)$ and define $W(a,b)\varphi_j=\omega^{bj}\varphi_{a+j}$. A family is Weyl covariant if, for every $a,b,z\in\mathbb Z_d$ and $\rho\in M_d(\mathbb C)$,
    $$
    W(a,b)J_z(\rho)W(a,b)^*
      =J_{a+z}\bigl(W(a,b)\rho W(a,b)^*\bigr).
    $$
