-- Prove2me | Theorems.hex_93.hex_1d.Thm_GlobalTheory_CompanionTheory_UnitNorm_exists_norm_eval
-- name    : GlobalTheory.CompanionTheory.UnitNorm.exists_norm_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:20.608852+00:00
-- url     : https://prove2.me/theorems/931d1899-9c7f-4aa1-8b3e-10519ced70b4
-- title:
--   Unit Norm: exists norm eval
-- statement:
--   The Unit Norm construction uses the exists norm eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L97-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L97-L153

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {k E O O' : Type} [Field k] [Field E] [Algebra k E] [CommRing O] [CommRing O']
  [Algebra O O'] [Algebra O k] [Algebra O E] [IsScalarTower O k E]

theorem GlobalTheory.CompanionTheory.UnitNorm.exists_norm_eval (j : O' →ₐ[O] E) (σ : E ≃ₐ[k] E) (τ : O' ≃ₐ[O] O')
    (hτ : ∀ x, σ (j x) = j (τ x)) (S : Subring E) (hS : ∀ x, j x ∈ S) {n : ℕ}
    (γ : GL (Fin n) k) (P : O[X])
    (hP : P.map (algebraMap O k) = (γ : Matrix (Fin n) (Fin n) k).charpoly)
    (s : (O' ⊗[O] AdjoinRoot P)ˣ)
    (hs : ∏ i ∈ Finset.range (Module.finrank k E),
        Algebra.TensorProduct.map ((τ ^ i : O' ≃ₐ[O] O').toAlgHom) (AlgHom.id O (AdjoinRoot P))
          (s : O' ⊗[O] AdjoinRoot P) =
      Algebra.TensorProduct.includeRight (AdjoinRoot.root P)) :
    ∃ c : GL (Fin n) E,
      (∃ p : E[X], (c : Matrix (Fin n) (Fin n) E) =
          aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p ∧ ∀ i, p.coeff i ∈ S) ∧
      (∃ q : E[X], ((c⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
          aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) q ∧ ∀ i, q.coeff i ∈ S) ∧
      normGL σ c = incl γ := by sorry
