-- Prove2me | Theorems.hex_57.hex_85.Thm_GlobalTheory_TangentLift_exists_lift_of_isNilpotent
-- name    : GlobalTheory.TangentLift.exists_lift_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:42:17.181668+00:00
-- url     : https://prove2.me/theorems/57857ebf-558a-588e-93af-7379ebb9c777
-- title:
--   Tangent Lift: exists lift of is Nilpotent
-- statement:
--   The Tangent Lift construction uses the exists lift of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsLiftOfIsNilpotent.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsLiftOfIsNilpotent.lean#L17-L45

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLiftOfIsNilpotent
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
open GlobalTheory GlobalTheory.TangentLift
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.TangentLift.exists_lift_of_isNilpotent {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] {B C : CommRingCat.{0}} (π : B ⟶ C)
    (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.hom)) (s : Spec B ⟶ S) (x₀ : Spec C ⟶ X)
    (h : x₀ ≫ f = Spec.map π ≫ s) (e : X) (he : ∀ p, x₀ p = e) :
    ∃ x : Spec B ⟶ X, Spec.map π ≫ x = x₀ ∧ x ≫ f = s := by sorry
