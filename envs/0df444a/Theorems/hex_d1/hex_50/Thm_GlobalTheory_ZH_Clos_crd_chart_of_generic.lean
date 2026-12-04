-- Prove2me | Theorems.hex_d1.hex_50.Thm_GlobalTheory_ZH_Clos_crd_chart_of_generic
-- name    : GlobalTheory.ZH.Clos.crd_chart_of_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:53.592034+00:00
-- url     : https://prove2.me/theorems/d15017fd-b0b2-54cf-a015-861b3c2e61a1
-- title:
--   Clos: crd chart of generic
-- statement:
--   The Clos construction uses the crd chart of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyOfFourPropertiesGroupScheme.lean#L30-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyOfFourPropertiesGroupScheme.lean#L30-L58

import Mathlib
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModelStatement
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelRelAmpleAndPrincipalAbelianLocusStatement
import Definitions.hex_9c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaDividedByConstantNonvanishingFibresStatement
import Definitions.hex_3d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionsPowLineBundleFromLocalBasisStatement
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBasesStatement
import Definitions.hex_91.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnifPullbackOfUnifRing
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEq
import Definitions.hex_ea.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZeroStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSectionsStatement
import Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChangeStatement
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyOfFourPropertiesGroupScheme
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
  {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J}

theorem GlobalTheory.ZH.Clos.crd_chart_of_generic (C : Clos ρ M U₀ EE) (l : C.Λ) {K : Type} [Field K] (β : Ω →+* K)
    (x : Sp K ⟶ (C.P.hom ⁻¹ᵁ C.W l).toScheme) (hx : x ≫ (C.P.hom ⁻¹ᵁ C.W l).ι ≫ C.P.hom = spMap β ≫ M.pt)
    (s : S.J → K) (hs : Crd C.O1 C.st (x ≫ (C.P.hom ⁻¹ᵁ C.W l).ι) s) (b : Matrix S.J S.J Ω) (m' : Matrix S.J S.J K)
    (hm : m' * (b * (C.c l).map (valF M.pt (C.W l))).map β = 1) (d : K) (hd : d ≠ 0) (t : S.J → K)
    (ht : ∀ i, ∑ j, β (b i j) * s j = d * t i) :
    Crd (C.O1.pull (C.P.hom ⁻¹ᵁ C.W l).ι) (C.σ l) x (m'.mulVec t) := by sorry
