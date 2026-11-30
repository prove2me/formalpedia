-- Prove2me | Theorems.hex_7e.hex_1a.Thm_GlobalTheory_CompanionTheory_UnitNorm_evalT_tmul
-- name    : GlobalTheory.CompanionTheory.UnitNorm.evalT_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:17.722521+00:00
-- url     : https://prove2.me/theorems/7e1a0242-18eb-43b5-8b83-ae070b6ac1b6
-- title:
--   Unit Norm: eval T tmul
-- statement:
--   The Unit Norm construction uses the eval T tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapIntegralProperty.lean#L39-L42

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

theorem GlobalTheory.CompanionTheory.UnitNorm.evalT_tmul (j : O' →ₐ[O] E) (P : O[X]) (M : Matrix (Fin n) (Fin n) E)
    (hM : aeval M P = 0) (x : O') (r : AdjoinRoot P) :
    evalT j P M hM (x ⊗ₜ r) = algebraMap E _ (j x) * evalRight P M hM r := by sorry
