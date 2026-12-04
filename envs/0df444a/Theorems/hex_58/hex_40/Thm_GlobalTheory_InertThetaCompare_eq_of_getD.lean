-- Prove2me | Theorems.hex_58.hex_40.Thm_GlobalTheory_InertThetaCompare_eq_of_getD
-- name    : GlobalTheory.InertThetaCompare.eq_of_getD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:33:30.076735+00:00
-- url     : https://prove2.me/theorems/58405dea-8448-5249-9344-4b53e3b889ae
-- title:
--   Inert Theta Compare: eq of get D
-- statement:
--   The Inert Theta Compare construction uses the eq of get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L24-L28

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

theorem GlobalTheory.InertThetaCompare.eq_of_getD {n : ℕ} {d d' : List ℤ} (h1 : d.length = n) (h2 : d'.length = n)
    (h : ∀ i : Fin n, d.getD i.1 0 = d'.getD i.1 0) : d = d' := by sorry
