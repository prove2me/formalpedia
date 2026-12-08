-- Prove2me | Theorems.hex_ad.hex_ac.Thm_IndistCorr_lemma_4_2_fermions
-- name    : IndistCorr.lemma_4_2_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:33.702916+00:00
-- url     : https://prove2.me/theorems/adac3bad-6c14-5405-81c0-930a0df5aac1
-- title:
--   Lemma 4.2 (fermions): a two-fermion state in $A(H_{2K}\otimes H_{2K})$ has Slater rank $<N$ iff all contractions (46) of $N$ copies of $w$ with $\varepsilon$ vanish
-- statement:
--   A two-fermion state $|w\rangle=\sum_{i,j=1}^{2K}w_{ij}f^\dagger_if^\dagger_j|0\rangle\in A(H_{2K}\otimes H_{2K})$ has Slater rank $<N$ ($1\le N\le K$) if and only if for all $1\le\alpha_1<\dots<\alpha_{2(K-N)}\le2K$,
--   $$\sum_{i_1,\dots,i_{2N}=1}^{2K}w_{i_1i_2}\cdots w_{i_{2N-1}i_{2N}}\,\varepsilon_{i_1\dots i_{2N}\alpha_1\dots\alpha_{2(K-N)}}=0.\qquad(46)$$
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: fermionic Slater rank = number of blocks of (6) → rank(w)/2; reason: (6) has rank 2r and w ↦ UwUᵀ preserves rank
--   - reading: range of N not printed → 1 ≤ N ≤ K; reason: Slater ranks of states in H_{2K} lie in 1..K and (46) needs 2(K − N) ≥ 0 indices α
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.2 (fermions), p. 20 (PDF 20)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.2 (fermions)** (arXiv:quant-ph/0203060v1, p. 20). A two-fermion state
`|w⟩ ∈ A(H_{2K}⊗H_{2K})` has Slater rank `< N` (`1 ≤ N ≤ K`) if and only if for all
`α₁ < … < α_{2(K−N)}`, `Σ_{i₁…i_{2N}} w_{i₁i₂}⋯w_{i_{2N−1}i_{2N}} ε_{i₁…i_{2N}α₁…α_{2(K−N)}} = 0`
(46). -/
theorem lemma_4_2_fermions (K N : ℕ) (hN : 1 ≤ N) (hNK : N ≤ K)
    (w : Matrix (Fin (2 * K)) (Fin (2 * K)) ℂ) (hw : IsFermState2 w) :
    fermSlaterRank w < N ↔ ∀ α : Fin (2 * (K - N)) → Fin (2 * K), StrictMono α →
      ∑ i : Fin (2 * N) → Fin (2 * K), pairProd w i * (levi (Fin.append i α) : ℂ) = 0 := by sorry

end IndistCorr
