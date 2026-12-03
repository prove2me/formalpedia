-- Prove2me | Theorems.hex_5a.hex_76.Thm_GlobalTheory_ThetaUnit_exists_powerSection_of_chartFunctions
-- name    : GlobalTheory.ThetaUnit.exists_powerSection_of_chartFunctions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:56:56.812402+00:00
-- url     : https://prove2.me/theorems/5a76ab0a-5d48-535a-bad5-e11dd9fa6005
-- title:
--   Theta Unit: exists power Section of chart Functions
-- statement:
--   The Theta Unit construction uses the exists power Section of chart Functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L46-L56

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}

theorem GlobalTheory.ThetaUnit.exists_powerSection_of_chartFunctions (s : L.Sec) : ∃ t : H0 L 1, ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (k : L.ι), r z ∈ L.U k →
    gs r z (LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => k)) (t.f fun _ => k) = gs r z (L.U k) (s.f k) := by sorry
