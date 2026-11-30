-- Prove2me | Theorems.hex_86.hex_e4.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_map
-- name    : GlobalTheory.CompanionTheory.UnitNorm.evalT_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:35.974808+00:00
-- url     : https://prove2.me/theorems/86e4f727-8d9c-458c-ae0a-756df17b2f79
-- title:
--   Unit Norm: eval T map
-- statement:
--   The Unit Norm construction uses the eval T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L62-L81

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
variable {O O' E : Type} [CommRing O] [CommRing O'] [Algebra O O'] [Field E] [Algebra O E]
  {n : ℕ}

theorem GlobalTheory.CompanionTheory.UnitNorm.evalT_map (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (τ : O' →ₐ[O] O') (s : E →ₐ[O] E) (hs : ∀ x, s (j x) = j (τ x))
    (hMs : M.map s = M) (t : O' ⊗[O] AdjoinRoot P) :
    (evalT j P M hM t).map s =
      evalT j P M hM (Algebra.TensorProduct.map τ (AlgHom.id O (AdjoinRoot P)) t) := by sorry
