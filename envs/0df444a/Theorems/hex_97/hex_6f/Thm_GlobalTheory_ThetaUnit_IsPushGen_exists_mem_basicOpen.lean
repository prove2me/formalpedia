-- Prove2me | Theorems.hex_97.hex_6f.Thm_GlobalTheory_ThetaUnit_IsPushGen_exists_mem_basicOpen
-- name    : GlobalTheory.ThetaUnit.IsPushGen.exists_mem_basicOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:40:57.203744+00:00
-- url     : https://prove2.me/theorems/976fa659-aba9-5804-862e-61b0c0cfb01f
-- title:
--   Is Push Gen: exists mem basic Open
-- statement:
--   The Is Push Gen construction uses the exists mem basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L132-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowerSectionOfChartFunctions.lean#L132-L143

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

theorem GlobalTheory.ThetaUnit.IsPushGen.exists_mem_basicOpen {G : Over X} {L : LB G.left} (hP : PushInvertible G L) {V : X.Opens}
    {θ : ∀ i, Γ(G.left, G.hom ⁻¹ᵁ V ⊓ L.U i)} (h : IsPushGen G L V θ) {x : X} (hx : x ∈ V) :
    ∃ (g : G.left) (i : L.ι), G.hom g = x ∧ g ∈ G.left.basicOpen (θ i) := by sorry
