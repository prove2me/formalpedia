-- Prove2me | Theorems.hex_c0.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralityWeylConditions_formLoss_of_valLoss
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions.formLoss_of_valLoss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:34.312723+00:00
-- url     : https://prove2.me/theorems/c076fd0f-911c-5f02-8121-8a6d16bd8747
-- title:
--   Integrality Weyl Conditions: form Loss of val Loss
-- statement:
--   The Integrality Weyl Conditions construction uses the form Loss of val Loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/KernelAwayPrimes.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/KernelAwayPrimes.lean#L117-L124

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_2d.hex_1f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_KernelAwayPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions.formLoss_of_valLoss {Dx : DivX D} {Tw : TwForms D} (E : KerEnt D Dx Tw) (X : ErrX D) {u : D.what₂.Word}
    {μ : D.what₂.Tup} (O : LiftObj D (D.chTw u μ)) (ig : Fin 2) (w : D.what₂.places.Pl) (i : ℕ)
    (h : ValLoss E X O ig w i) (h0 : LatTie E O w i) (h1 : LatTie E O w (i + 1)) : FormLoss Tw X u μ ig w i := by sorry
