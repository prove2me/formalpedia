-- Prove2me | Theorems.hex_96.hex_70.Thm_IndistCorr_lemma_4_4_fermions
-- name    : IndistCorr.lemma_4_4_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:34.951118+00:00
-- url     : https://prove2.me/theorems/9670d124-16bd-58f3-ab97-8f230cc7a718
-- title:
--   Lemma 4.4 (fermions): a three-fermion state has Slater rank one iff $\sum w_{ijk}a_iw_{lmn}a_l\varepsilon_{jkmn\alpha_1\dots\alpha_{2(K-2)}}=0$ for all $\alpha$, $a$
-- statement:
--   A three-fermion pure state $|w\rangle=\sum_{i,j,k=1}^{2K}w_{ijk}f^\dagger_if^\dagger_jf^\dagger_k|0\rangle$ has Slater rank one if and only if for all $1\le\alpha_1<\dots<\alpha_{2(K-2)}\le2K$ and all $\vec a\in\mathbb C^{2K}$,
--   $$\sum_{i,j,k,l,m,n=1}^{2K}w_{ijk}a_i\,w_{lmn}a_l\,\varepsilon_{jkmn\alpha_1\dots\alpha_{2(K-2)}}=0.\qquad(55)$$
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: Slater rank one: in some basis |w⟩ = f†₁⋯f†_N|0⟩ ((53), (61)) → IsFermSlaterRankOne: transformTensor U w = c • slaterDetTensor for a unitary U and c ≠ 0; reason: the nonzero multiple makes the notion apply to the unnormalized R_|a⟩|w⟩; for normalized states it is a phase, absorbed by U
--   - encoding: (55) for K ≥ 2 (2(K − 2) indices α) → K : ℕ arbitrary, K − 2 truncated; for K ≤ 1 the ε has fewer than 2K indices and is 0; reason: for K ≤ 1 there is no normalized three-fermion state (2K < 3), so nothing changes
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.4 (fermions), p. 22 (PDF 22)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.4 (fermions)** (arXiv:quant-ph/0203060v1, p. 22). A three-fermion pure state `|w⟩`
(single-particle space `H_{2K}`) has Slater rank one if and only if for all
`α₁ < … < α_{2(K−2)}` and all `a ∈ ℂ^{2K}`,
`Σ_{ijklmn} wᵢⱼₖ aᵢ wₗₘₙ aₗ ε_{jkmnα₁…α_{2(K−2)}} = 0` (55). -/
theorem lemma_4_4_fermions (K : ℕ) (w : (Fin 3 → Fin (2 * K)) → ℂ) (hw : IsFermStateN w) :
    IsFermSlaterRankOne w ↔ ∀ α : Fin (2 * (K - 2)) → Fin (2 * K), StrictMono α →
      ∀ a : Fin (2 * K) → ℂ,
        ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, w ![i, j, k] * a i * w ![l, m, n] * a l *
          (levi (Fin.append ![j, k, m, n] α) : ℂ) = 0 := by sorry

end IndistCorr
