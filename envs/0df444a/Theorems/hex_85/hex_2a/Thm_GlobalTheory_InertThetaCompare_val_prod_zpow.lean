-- Prove2me | Theorems.hex_85.hex_2a.Thm_GlobalTheory_InertThetaCompare_val_prod_zpow
-- name    : GlobalTheory.InertThetaCompare.val_prod_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:31:40.335233+00:00
-- url     : https://prove2.me/theorems/852a0c86-d76b-5662-92d2-4a1d13806480
-- title:
--   Inert Theta Compare: val prod zpow
-- statement:
--   The Inert Theta Compare construction uses the val prod zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L60-L70

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.InertThetaCompare.val_prod_zpow {ϖ : L} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    Valued.v (∏ i ∈ s, ϖ ^ f i) = WithZero.exp (-∑ i ∈ s, f i) := by sorry
