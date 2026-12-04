-- Prove2me | Theorems.hex_84.hex_31.Thm_GlobalTheory_InertThetaCompare_anti_getD
-- name    : GlobalTheory.InertThetaCompare.anti_getD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:21:24.135969+00:00
-- url     : https://prove2.me/theorems/84310126-c609-5c5b-9520-6c845c0e332a
-- title:
--   Inert Theta Compare: anti get D
-- statement:
--   The Inert Theta Compare construction uses the anti get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L15-L22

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

theorem GlobalTheory.InertThetaCompare.anti_getD {n : ℕ} {d : List ℤ} (h1 : d.length = n) (h2 : d.Pairwise (fun a b => b ≤ a)) :
    Antitone fun i : Fin n => d.getD i.1 0 := by sorry
