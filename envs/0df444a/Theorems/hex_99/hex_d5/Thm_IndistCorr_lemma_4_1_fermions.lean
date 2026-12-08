-- Prove2me | Theorems.hex_99.hex_d5.Thm_IndistCorr_lemma_4_1_fermions
-- name    : IndistCorr.lemma_4_1_fermions
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:32.544411+00:00
-- url     : https://prove2.me/theorems/99d570d2-9019-5f1a-b88e-656e99bfc849
-- title:
--   Lemma 4.1 (fermions): a two-fermion state in $\mathbb C^6$ has Slater rank one iff $\sum w_{ij}w_{kl}\varepsilon_{ijkl\alpha\beta}=0$ for all $\alpha<\beta$
-- statement:
--   Let $|w\rangle=\sum_{i,j=1}^6w_{ij}f^\dagger_if^\dagger_j|0\rangle$ be a two-fermion state in a six-dimensional single-particle space. Then $|w\rangle$ has Slater rank one if and only if for all $1\le\alpha<\beta\le6$,
--   $$\sum_{i,j,k,l=1}^6w_{ij}w_{kl}\,\varepsilon_{ijkl\alpha\beta}=0.\qquad(45)$$
--
--   Differences from the source:
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
--   - encoding: fermionic Slater rank = number of blocks of (6) → rank(w)/2; reason: (6) has rank 2r and w ↦ UwUᵀ preserves rank
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Lemma 4.1 (fermions), p. 20 (PDF 20)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Lemma 4.1 (fermions)** (arXiv:quant-ph/0203060v1, p. 20). A two-fermion state
`|w⟩ = Σᵢⱼ wᵢⱼ f†ᵢ f†ⱼ|0⟩` in a six-dimensional single-particle space has Slater rank one if and
only if `Σ_{ijkl} wᵢⱼ wₖₗ ε_{ijklαβ} = 0` for all `α < β` (45). -/
theorem lemma_4_1_fermions (w : Matrix (Fin 6) (Fin 6) ℂ) (hw : IsFermState2 w) :
    fermSlaterRank w = 1 ↔ ∀ α β : Fin 6, α < β →
      ∑ i, ∑ j, ∑ k, ∑ l, w i j * w k l * (levi ![i, j, k, l, α, β] : ℂ) = 0 := by sorry

end IndistCorr
