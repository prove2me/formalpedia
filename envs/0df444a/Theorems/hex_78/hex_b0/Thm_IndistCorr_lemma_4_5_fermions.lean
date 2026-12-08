-- Prove2me | Theorems.hex_78.hex_b0.Thm_IndistCorr_lemma_4_5_fermions
-- name    : IndistCorr.lemma_4_5_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.403776+00:00
-- url     : https://prove2.me/theorems/78b03fd5-1b9a-5f0a-88e1-05000307815e
-- title:
--   Lemma 4.5 (fermions) (corrected: $N\ge3$): an $N$-fermion state has Slater rank one iff every $R_{|a\rangle}|w\rangle$ has Slater rank one or is zero
-- statement:
--   A pure $N$-fermion state $|w\rangle$, $N\ge3$, with single-particle space $H_{2K}$ has Slater rank one if and only if for every $|a\rangle\in H_{2K}$ the $(N-1)$-fermion state
--   $$R_{|a\rangle}|w\rangle=N\sum_{i_1,\dots,i_N=1}^{2K}w_{i_1\dots i_N}a_{i_N}f^\dagger_{i_1}\cdots f^\dagger_{i_{N-1}}|0\rangle\qquad(63)$$
--   has Slater rank one or is zero.
--
--   Differences from the source:
--   - correction: "A pure N-fermion state" (any N) → N = n + 1 with n ≥ 2, i.e. N ≥ 3; reason: at N = 2 every R_|a⟩|w⟩ is a one-fermion state, which always has Slater rank one or is zero, so the printed equivalence would make every two-fermion state Slater rank one — false for w₁₂ = w₃₄ = −w₂₁ = −w₄₃ = 1/(2√2) (Slater rank 2); the section treats "three- and multi-fermion states" (Section 4.2) and the lemma generalizes Lemma 4.3 (N = 3)
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: Slater rank one: in some basis |w⟩ = f†₁⋯f†_N|0⟩ ((53), (61)) → IsFermSlaterRankOne: transformTensor U w = c • slaterDetTensor for a unitary U and c ≠ 0; reason: the nonzero multiple makes the notion apply to the unnormalized R_|a⟩|w⟩; for normalized states it is a phase, absorbed by U
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.5 (fermions), p. 23 (PDF 23)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.5 (fermions)** (arXiv:quant-ph/0203060v1, p. 23; `N ≥ 3`). A pure `N`-fermion state
(`N = n + 1`, single-particle space `H_{2K}`) has Slater rank one if and only if for every
`|a⟩ ∈ H_{2K}` the `(N−1)`-fermion state `R_|a⟩|w⟩ = N Σ w_{i₁…i_N} a_{i_N} f†_{i₁}⋯f†_{i_{N−1}}|0⟩`
(63) has Slater rank one or is zero. -/
theorem lemma_4_5_fermions (K n : ℕ) (hn : 2 ≤ n) (w : (Fin (n + 1) → Fin (2 * K)) → ℂ)
    (hw : IsFermStateN w) :
    IsFermSlaterRankOne w ↔
      ∀ a : Fin (2 * K) → ℂ, IsFermSlaterRankOne (contractLast a w) ∨ contractLast a w = 0 := by sorry

end IndistCorr
