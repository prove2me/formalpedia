-- Prove2me | Theorems.hex_b0.hex_6f.Thm_DaviesMFHeis_proposition_D_2
-- name    : DaviesMFHeis.proposition_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:41.303393+00:00
-- url     : https://prove2.me/theorems/b06ff0cc-b173-585f-b796-18b84f02d6cf
-- title:
--   Proposition D.2 — $\min\{\pi([s_{\min},m]),\pi([m,s_{\max}])\}\le O(1)n^{1/2}\pi(m)$ ($\beta\ne2$), $O(1)n^{3/4}\pi(m)$ ($\beta=2$) (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition D.2.** Let $\pi(s)=\mathrm{Tr}[\Pi_s\rho]$ be the stationary distribution of the coarse-grained Pauli master equation and $\pi([a,b])=\sum_{s\in\mathcal S,\ a\le s\le b}\pi(s)$.
--
--   1. For every $\beta\ge0$, $\beta\ne2$, there is $C$ such that for all $n\ge1$ and $m\in\mathcal S$: $\ \min\{\pi([s_{\min},m]),\pi([m,s_{\max}])\}\le C\,n^{1/2}\pi(m)$.
--   2. There is $C$ such that for all $n\ge1$ and $m\in\mathcal S$, at $\beta=2$: $\ \min\{\pi([s_{\min},m]),\pi([m,s_{\max}])\}\le C\,n^{3/4}\pi(m)$.
--
--   It controls the conductance in Cheeger's inequality (Corollary D.3).
--
--   Differences from the source:
--   - reading: Θ(·)/Ω(·)/O(·) as functions of n at fixed β → constants chosen after β (depending on β only) and before n, valid for every n ≥ 1; reason: the paper's convention (p. 3; footnote 10, p. 14); each gap is positive and finite for fixed n, so a bound for large n extends to all n by adjusting the constant
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition D.2, p. 38

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition D.2** (p. 38). For `β ≠ 2` there is `C` (depending on `β`) with
`min{π([s_min, m]), π([m, s_max])} ≤ C n^{1/2} π(m)` for every `n` and `m ∈ S`; at `β = 2` the same
holds with `n^{3/4}`. -/
theorem proposition_D_2 :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m ∈ spins n,
      min (piSpin β n 0 m) (piSpin β n m (n / 2)) ≤ C * Real.sqrt n * piS β n m) ∧
    (∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ m ∈ spins n,
      min (piSpin 2 n 0 m) (piSpin 2 n m (n / 2)) ≤
        C * (n : ℝ) ^ (3 / 4 : ℝ) * piS 2 n m) := by sorry

end DaviesMFHeis
