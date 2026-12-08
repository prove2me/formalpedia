-- Prove2me | Theorems.hex_d5.hex_82.Thm_QCloneFan_lemma_1
-- name    : QCloneFan.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:44.559849+00:00
-- url     : https://prove2.me/theorems/d5822597-335e-5855-a3be-3abe5f7c380a
-- title:
--   Lemma 1 — every bipartite state is Σ_k X^a_k ⊗ X^b_k with X^a_k ≥ 0 and {X^b_k} linearly independent
-- statement:
--   Every bipartite state can be written `ρ_ab = Σ_k X^a_k ⊗ X^b_k` with every `X^a_k` positive semidefinite and `{X^b_k}` linearly independent.
--
--   Differences from the source:
--   - encoding: Σ_k with X^a_k non-negative → finite family Fin K with every X^a_k positive semidefinite; reason: a non-negative operator is positive semidefinite; the decomposition is finite in finite dimension
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Lemma 1, p. 11

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Lemma 1** (arXiv:1301.2956v4, Sec. II.D, p. 11). Every bipartite state can be written
`ρ_ab = Σ_k X^a_k ⊗ X^b_k` with every `X^a_k` positive semidefinite and `{X^b_k}` linearly
independent. -/
theorem lemma_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ (K : ℕ) (X : Fin K → Matrix a a ℂ) (Y : Fin K → Matrix b b ℂ),
      (∀ k, (X k).PosSemidef) ∧ LinearIndependent ℂ Y ∧ ρ = ∑ k, X k ⊗ₖ Y k := by sorry

end QCloneFan
