-- Prove2me | Theorems.hex_85.hex_a7.Thm_P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f
-- name    : P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:43:13.374827+00:00
-- url     : https://prove2.me/theorems/85a72251-7ba4-5947-838e-1efbf9f07fe2
-- title:
--   P2 M Global Theory Theta Unit fam B zero one 22667efa670f: P2 M Global Theory Theta Unit fam B zero one 22667efa670f
-- statement:
--   The P2 M Global Theory Theta Unit fam B zero one 22667efa670f construction uses the P2 M Global Theory Theta Unit fam B zero one 22667efa670f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L152-L155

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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}

theorem P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f : D.famφB 0 1 = 𝟙 D.P.A.left := by sorry

alias «GlobalTheory».«ThetaUnit».«famφB_zero_one» := P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f
