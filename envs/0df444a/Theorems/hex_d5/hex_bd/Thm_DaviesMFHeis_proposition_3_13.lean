-- Prove2me | Theorems.hex_d5.hex_bd.Thm_DaviesMFHeis_proposition_3_13
-- name    : DaviesMFHeis.proposition_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:01.31966+00:00
-- url     : https://prove2.me/theorems/d5bdcd86-f9e6-592a-a743-baf260d4cce5
-- title:
--   Proposition 3.13 — $\mathcal L_{\rm loc}=\frac1n\mathcal L_{su(2)}+\mathcal L_{\{B_4,\dots,B_{3n}\}}$, hence $0\le-\frac1n\mathcal L_{su(2)}\le-\mathcal L_{\rm loc}$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition 3.13 ($\mathcal L_{\rm loc}$ simulates $\mathcal L_{su(2)}$).** For $\beta\ge0$ and $n\ge1$ there are jump operators $B_4,\dots,B_{3n}$ such that
--
--   $$\mathcal L_{\rm loc}=\frac1n\mathcal L_{su(2)}+\mathcal L_{\{B_4,\dots,B_{3n}\}},$$
--
--   where $\mathcal L_{\{B_b\}}$ is the Davies generator of $H$ with the jumps $B_b$, inverse temperature $\beta$ and the Metropolis weight. Moreover $-\mathcal L_{\{B_b\}}\ge0$, and hence, as quadratic forms in the KMS inner product,
--
--   $$0\le\Big\langle X,-\tfrac1n\mathcal L_{su(2)}(X)\Big\rangle_\rho\le\langle X,-\mathcal L_{\rm loc}(X)\rangle_\rho\qquad\text{for all }X.$$
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.13, p. 16

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 3.13** (p. 16). There are jump operators `B_4, …, B_{3n}` with
`L_loc = (1/n) L_{su(2)} + L_{{B_4,…,B_{3n}}}` (Davies generator with the same `H`, `β`, weight);
`−L_{{B_b}} ≥ 0`, hence `0 ≤ −(1/n) L_{su(2)} ≤ −L_loc` as KMS quadratic forms. -/
theorem proposition_3_13 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : Fin (3 * n - 3) → Op n,
      Lloc β n = ((n : ℂ)⁻¹) • Lsu2 n + daviesGen (Hn_isHermitian n) (metropolis β) B ∧
      (∀ X : Op n, 0 ≤ dirichlet β (daviesGen (Hn_isHermitian n) (metropolis β) B) X) ∧
      ∀ X : Op n, 0 ≤ dirichlet β (((n : ℂ)⁻¹) • Lsu2 n) X ∧
        dirichlet β (((n : ℂ)⁻¹) • Lsu2 n) X ≤ dirichlet β (Lloc β n) X := by sorry

end DaviesMFHeis
