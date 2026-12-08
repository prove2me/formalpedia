-- Prove2me | Theorems.hex_8e.hex_5b.Thm_IndistCorr_lemma_4_3_fermions
-- name    : IndistCorr.lemma_4_3_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:34.044452+00:00
-- url     : https://prove2.me/theorems/8e5bedab-acab-52be-ae32-ad6cd8b1eccf
-- title:
--   Lemma 4.3 (fermions): a three-fermion state has Slater rank one iff every $R_{|a\rangle}|w\rangle$ has Slater rank one or is zero
-- statement:
--   A three-fermion state $|w\rangle=\sum_{i,j,k=1}^{2K}w_{ijk}f^\dagger_if^\dagger_jf^\dagger_k|0\rangle\in A(H_{2K}\otimes H_{2K}\otimes H_{2K})$ is not correlated (has Slater rank one) if and only if for every $|a\rangle\in H_{2K}$ the two-fermion state
--   $$R_{|a\rangle}|w\rangle=3\sum_{i,j=1}^{2K}\sum_{k=1}^{2K}w_{ijk}a_k\,f^\dagger_if^\dagger_j|0\rangle\qquad(54)$$
--   has Slater rank one or is zero.
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: Slater rank one: in some basis |w⟩ = f†₁⋯f†_N|0⟩ ((53), (61)) → IsFermSlaterRankOne: transformTensor U w = c • slaterDetTensor for a unitary U and c ≠ 0; reason: the nonzero multiple makes the notion apply to the unnormalized R_|a⟩|w⟩; for normalized states it is a phase, absorbed by U
--   - encoding: fermionic Slater rank = number of blocks of (6) → rank(w)/2; reason: (6) has rank 2r and w ↦ UwUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.3 (fermions), p. 22 (PDF 22)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.3 (fermions)** (arXiv:quant-ph/0203060v1, p. 22). A three-fermion state
`|w⟩ ∈ A(H_{2K}⊗H_{2K}⊗H_{2K})` has Slater rank one if and only if for every `|a⟩ ∈ H_{2K}` the
two-fermion state `R_|a⟩|w⟩ = 3 Σᵢⱼ Σₖ wᵢⱼₖ aₖ f†ᵢ f†ⱼ|0⟩` (54) has Slater rank one or is zero. -/
theorem lemma_4_3_fermions (K : ℕ) (w : (Fin 3 → Fin (2 * K)) → ℂ) (hw : IsFermStateN w) :
    IsFermSlaterRankOne w ↔
      ∀ a : Fin (2 * K) → ℂ, fermSlaterRank (contract3 a w) = 1 ∨ contract3 a w = 0 := by sorry

end IndistCorr
