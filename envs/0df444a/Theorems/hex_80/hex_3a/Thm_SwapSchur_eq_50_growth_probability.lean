-- Prove2me | Theorems.hex_80.hex_3a.Thm_SwapSchur_eq_50_growth_probability
-- name    : SwapSchur.eq_50_growth_probability
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.039467+00:00
-- url     : https://prove2.me/theorems/803a3c04-7db8-5317-b96f-6188c3787155
-- title:
--   Eq. (50): a uniformly random further qudit joins a k-qudit antisymmetric block with average probability ≥ Σ_{i>k} λ_i/((n−k)(k+1))
-- statement:
--   Let $\lambda\vdash n$ (at most $d$ rows), $1\le k<n$, and $\sigma$ a density matrix with $\Pi_\lambda\sigma\Pi_\lambda=\sigma$ whose first $k$ qudits lie in the antisymmetric subspace, $\Pi^-_{1,\dots,k}\sigma\Pi^-_{1,\dots,k}=\sigma$. Then
--   $$\mathbb E_r\,\mathrm{tr}(\Pi^-_{1,\dots,k,r}\sigma)=\frac1{n-k}\sum_{r=k+1}^n\mathrm{tr}(\Pi^-_{1,\dots,k,r}\sigma)\ \ge\ \frac{\sum_{i=k+1}^d\lambda_i}{(n-k)(k+1)}.$$
--
--   Differences from the source:
--   - reading: E_r tr(M_r σ_B) ≥ Σ_{i=k+1}^d µ_i/((n_B − k)(k + 1)) for the state of the system B (Eq. (50)), proved in Appendix C for σ, λ, n → the average over r of the left side of (42), for every λ-isotypic σ antisymmetric on its first k qudits; 1 ≤ k < n; reason: Appendix C states the bound in this form; the reduction to a state permutation invariant on the last n − k qudits (C2) is a proof step, since the average is invariant under that twirl; k ≥ 1 because a block starts with one qudit, and k < n so that a qudit r exists
--   - encoding: rows i = k + 1, …, d (1-based), qudits 1, …, n → rows i ∈ [k, d) (0-based rowLen), qudits Fin n with the first k = {0, …, k − 1}; reason: Lean convention
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Eq. (50) (Appendix C, Eq. (C8)), p. 32 (Eq. (50) p. 12; Eq. (C8) p. 33)

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Eq. (50)**, proved in Appendix C (Eq. (C8)), arXiv:2610.02103v1, pp. 12, 32-33. Let `σ` be a
state supported on the `λ`-isotypic component (`λ ⊢ n`, at most `d` rows) whose first `k` qudits
(`1 ≤ k < n`) lie in the antisymmetric subspace. Adjoining a uniformly random qudit `r` of the
remaining `n − k` enlarges the antisymmetric subsystem with average probability
`E_r tr(Π⁻_{1,…,k,r} σ) ≥ Σ_{i=k+1}^d λ_i / ((n − k)(k + 1))` (rows `0`-based below:
`Σ_{i ∈ [k, d)} λ.rowLen i`). -/
theorem eq_50_growth_probability {n d k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (lam : Partition d n)
    (σ : Op n d) (hσ : IsDensity σ)
    (hlam : isotypicProjector lam * σ * isotypicProjector lam = σ)
    (hA : antisymOn d (firstK n k) * σ * antisymOn d (firstK n k) = σ) :
    (∑ i ∈ Finset.Ico k d, (lam.val.rowLen i : ℝ)) / (((n : ℝ) - k) * ((k : ℝ) + 1)) ≤
      (1 / ((n : ℝ) - k)) *
        ∑ r ∈ (Finset.univ.filter fun r : Fin n => k ≤ r.val),
          (antisymOn d (insert r (firstK n k)) * σ).trace.re := by sorry

end SwapSchur
