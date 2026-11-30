-- Prove2me | Theorems.hex_be.hex_71.Thm_GlobalTheory_ZJ_OmTest_associated_generic
-- name    : GlobalTheory.ZJ.OmTest.associated_generic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:32:49.465701+00:00
-- url     : https://prove2.me/theorems/be713fa4-c001-52bc-aeb0-add07fe78a0b
-- title:
--   Om Test: associated generic
-- statement:
--   The Om Test construction uses the associated generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L195-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L195-L218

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

theorem GlobalTheory.ZJ.OmTest.associated_generic (z : (pullback τ.H.hom (Out.jK τ.V) :)) (i : T.O₁.ι) (k : E.L.L.ι)
    (hi : τ.f (pullback.fst τ.H.hom (Out.jK τ.V) z) ∈ T.O₁.U i)
    (hk : (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left (pullback.fst τ.H.hom (Out.jK τ.V) z) ∈ E.L.L.U k) :
    Associated (gs (pullback.fst τ.H.hom (Out.jK τ.V) ≫ τ.f) z _ (T.s.f i))
      (gs (pullback.fst τ.H.hom (Out.jK τ.V) ≫ (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left) z _ (E.θ.f k)) := by sorry
