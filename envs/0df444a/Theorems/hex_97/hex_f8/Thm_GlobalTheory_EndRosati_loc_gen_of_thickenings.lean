-- Prove2me | Theorems.hex_97.hex_f8.Thm_GlobalTheory_EndRosati_loc_gen_of_thickenings
-- name    : GlobalTheory.EndRosati.loc_gen_of_thickenings
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:59:21.571692+00:00
-- url     : https://prove2.me/theorems/97f830da-4481-5382-b301-d4b19eb50068
-- title:
--   End Rosati: loc gen of thickenings
-- statement:
--   The End Rosati construction uses the loc gen of thickenings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L123-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L123-L146

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiCubicalAdditive
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic

theorem GlobalTheory.EndRosati.loc_gen_of_thickenings (hG : GlobalFnsSt) {R : Type} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    (B : Over (Spec (CommRingCat.of R))) [GrpObj B] (hB : IsAbelianScheme B) (hp : AbLaw.IsProjBy B.hom)
    {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] (φ : K → (B.left ⟶ X)) (ε : K → ℤ)
    (h : ∀ e, ∃ t : LB.Gen (LB.LinComb L (fun k => pullback.fst B.hom (thick R I e) ≫ φ k) ε), t.IsGen)
    (s : Spec (CommRingCat.of R)) : ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
      ∃ t : LB.Gen (LB.LinComb L (fun k => (B.hom ⁻¹ᵁ U).ι ≫ φ k) ε), t.IsGen := by sorry
