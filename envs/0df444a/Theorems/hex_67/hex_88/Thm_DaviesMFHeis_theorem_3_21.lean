-- Prove2me | Theorems.hex_67.hex_88.Thm_DaviesMFHeis_theorem_3_21
-- name    : DaviesMFHeis.theorem_3_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:13.603273+00:00
-- url     : https://prove2.me/theorems/6788724b-50f8-55ed-93c2-8a6882d13558
-- title:
--   Theorem 3.21 — $\mathrm{gap}(\mathcal L_{\rm loc})\le\mathcal E[S^Z]/\mathrm{Var}[S^Z]\le c$ ($\beta<2$), $\le cn^{-1}\beta^2/(\beta-2)^2$ ($\beta>2$) (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.21 (spectral gap upper bounds).** There is a universal constant $c>0$ such that for every $n\ge1$ and every $\beta\ge0$, $\beta\ne2$,
--
--   $$\mathrm{gap}(\mathcal L_{\rm loc})\ \le\ \frac{\mathcal E[S^Z_{\rm tot}]}{\mathrm{Var}_\rho[S^Z_{\rm tot}]}\ \le\ \begin{cases}c & \beta<2,\\[2pt] n^{-1}\,\dfrac{c\,\beta^2}{(\beta-2)^2} & \beta>2.\end{cases}$$
--
--   The total magnetization witnesses the tightness of the lower bounds of Theorem 1.1 away from $\beta=2$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.21, p. 18

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.21** (p. 18). There is a universal `c > 0` such that for every `n ≥ 1` and `β ≥ 0`,
`β ≠ 2`: `gap(L_loc) ≤ E[S^Z_tot] / Var_ρ[S^Z_tot]`, and this ratio is `≤ c` if `β < 2` and
`≤ n^{−1} c β²/(β − 2)²` if `β > 2`. -/
theorem theorem_3_21 :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ β : ℝ, 0 ≤ β → β ≠ 2 →
      gap (Lloc β n) ≤
          ((dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) : ℝ) : EReal) ∧
      (β < 2 → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤ c) ∧
      (2 < β → dirichlet β (Lloc β n) (Stot n 2) / gibbsVar β (Stot n 2) ≤
        (n : ℝ)⁻¹ * (c * β ^ 2 / (β - 2) ^ 2)) := by sorry

end DaviesMFHeis
