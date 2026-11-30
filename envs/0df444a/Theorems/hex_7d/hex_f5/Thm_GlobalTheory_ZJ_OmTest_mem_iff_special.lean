-- Prove2me | Theorems.hex_7d.hex_f5.Thm_GlobalTheory_ZJ_OmTest_mem_iff_special
-- name    : GlobalTheory.ZJ.OmTest.mem_iff_special
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:30:39.083875+00:00
-- url     : https://prove2.me/theorems/7df5dcea-df61-5b39-85a4-77a5012e864e
-- title:
--   Om Test: mem iff special
-- statement:
--   The Om Test construction uses the mem iff special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L220-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L220-L271

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
variable {C : Core} (T : C.Theta) {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y) (E : T.Ext τ)

theorem GlobalTheory.ZJ.OmTest.mem_iff_special (h : IsPullback τ.f τ.H.hom C.GG.hom τ.y₀)
    (hN : Function.Surjective (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left) (x : τ.H.left)
    (hx : τ.H.hom x = IsLocalRing.closedPoint τ.V) :
    τ.f x ∈ Out.nonzeroLocus T.s ↔ (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left x ∈ Out.nonzeroLocus E.θ := by sorry
