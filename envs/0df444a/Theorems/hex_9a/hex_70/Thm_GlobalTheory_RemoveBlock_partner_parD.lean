-- Prove2me | Theorems.hex_9a.hex_70.Thm_GlobalTheory_RemoveBlock_partner_parD
-- name    : GlobalTheory.RemoveBlock.partner_parD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:24:31.703772+00:00
-- url     : https://prove2.me/theorems/9a70f3c6-10c3-5cc8-850e-ac672aa0a6fd
-- title:
--   Remove Block: partner par D
-- statement:
--   The Remove Block construction uses the partner par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L346-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L346-L356

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC

theorem GlobalTheory.RemoveBlock.partner_parD (D : D7) (τ : D.what₂.Tau) (i j : ℕ) (hi : i ≤ D.R.m) (hj : j < D.R.m) (h h' : ℚ) :
    shift h' ((grid D τ).parD i (j + 1)) =
      partner D.R.t true (-((grid D τ).e (j + 1) : ℚ) + h) (-((grid D τ).e (j + 1) : ℚ) + h')
        (shift h ((grid D τ).parD i j)) := by sorry
