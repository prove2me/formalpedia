-- Prove2me | Theorems.hex_d4.hex_2a.Thm_GlobalTheory_ThetaUnit_exists_pull_secOn
-- name    : GlobalTheory.ThetaUnit.exists_pull_secOn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:41:23.526769+00:00
-- url     : https://prove2.me/theorems/d42a402c-b82f-5d90-b73a-425e8ed199ce
-- title:
--   Theta Unit: exists pull sec On
-- statement:
--   The Theta Unit construction uses the exists pull sec On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L80-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L80-L130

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

theorem GlobalTheory.ThetaUnit.exists_pull_secOn {w : LB.Iso L' (L.pull F)} (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) {V : X.Opens}
    (hV : ∀ y, F y ∈ V) {s : ∀ j, Γ(X, V ⊓ L.U j)} (hs : s ∈ secOn L V) : ∃ t : H0 L' 1,
    (∀ y, y ∈ nonzeroLocus t ↔ ∃ j, F y ∈ X.basicOpen (s j)) ∧
    ∀ (R : Type) [CommRing R] (p : X' ⟶ Sp R) (r : R) (σ : H0 L' 1), PullsToMul p F w V s r σ ↔ SecIsMul p r t σ := by sorry
