-- Prove2me | Theorems.hex_93.hex_bc.Thm_DaviesMFHeis_lemma_3_23
-- name    : DaviesMFHeis.lemma_3_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:15.270857+00:00
-- url     : https://prove2.me/theorems/93bc39ef-e810-57a7-8687-6891d88aa2d8
-- title:
--   Lemma 3.23 — $\mathrm{Var}[S^Z_{\rm tot}]\ge c(\frac12-\frac1\beta)^2n^2$ for $\beta>2$ and $\ge cn$ for $\beta<2$, $c$ universal (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma 3.23 (variance of $S^Z_{\rm tot}$).** There is a universal constant $c>0$ such that for every $n\ge1$:
--
--   $$\mathrm{Var}_\rho[S^Z_{\rm tot}]\ \ge\ c\Big(\frac12-\frac1\beta\Big)^2n^2\quad(\beta>2),\qquad \mathrm{Var}_\rho[S^Z_{\rm tot}]\ \ge\ c\,n\quad(0\le\beta<2),$$
--
--   with $\mathrm{Var}_\rho[X]=\|X-\mathrm{Tr}[\rho X]\|_\rho^2$.
--
--   Differences from the source:
--   - reading: β < 2 → 0 ≤ β < 2; reason: the standing range β ≥ 0 of the paper
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma 3.23, p. 19

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma 3.23** (p. 19). There is a universal `c > 0` with `Var[S^Z_tot] ≥ c (1/2 − 1/β)² n²` for
`β > 2` and `Var[S^Z_tot] ≥ c n` for `β < 2`. -/
theorem lemma_3_23 :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (∀ β : ℝ, 2 < β → c * (1 / 2 - 1 / β) ^ 2 * (n : ℝ) ^ 2 ≤ gibbsVar β (Stot n 2)) ∧
      (∀ β : ℝ, 0 ≤ β → β < 2 → c * n ≤ gibbsVar β (Stot n 2)) := by sorry

end DaviesMFHeis
