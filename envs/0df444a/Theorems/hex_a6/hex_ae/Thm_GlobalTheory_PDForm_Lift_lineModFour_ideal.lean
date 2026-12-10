-- Prove2me | Theorems.hex_a6.hex_ae.Thm_GlobalTheory_PDForm_Lift_lineModFour_ideal
-- name    : GlobalTheory.PDForm.Lift.lineModFour_ideal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:47:20.488344+00:00
-- url     : https://prove2.me/theorems/a6aecd9a-6a8d-56d3-b3fd-a6252572a129
-- title:
--   Lift: line Mod Four ideal
-- statement:
--   The Lift construction uses the line Mod Four ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DivPowerCompatTwoFormDerivativeCompOneForm.lean#L394-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DivPowerCompatTwoFormDerivativeCompOneForm.lean#L394-L417

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Theorems.hex_cb.hex_81.Thm_GlobalTheory_SmoothLift_Data_lineModFour_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDForm
open GlobalTheory.SmoothLift
open Polynomial

theorem GlobalTheory.PDForm.Lift.lineModFour_ideal : (Lift.lineModFour.L.obj Inhab.wholeLine).J ≠ ⊥ ∧
    (Lift.lineModFour.L.obj Inhab.wholeLine).J ≠ ⊤ := by sorry
