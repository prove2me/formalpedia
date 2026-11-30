-- Prove2me | Theorems.hex_a3.hex_8f.Thm_GlobalTheory_CM_LieGlue_exists_glue
-- name    : GlobalTheory.CM.LieGlue.exists_glue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:20:07.65906+00:00
-- url     : https://prove2.me/theorems/a38f6ec5-f5ba-4833-9edf-ddb8e9c10a23
-- title:
--   Lie Glue: exists glue
-- statement:
--   The Lie Glue construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LieLatticeLocalBasisDescription.lean#L57-L90

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
variable {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.CM.LieGlue.exists_glue (f : R →+* R') (hf : Function.Injective f) {A : Over (Sp R)} [IsSeparated A.hom] {I : Type}
    (r : I → R) (hr : Ideal.span (Set.range r) = ⊤) (g : ∀ i, Localization.Away (r i) →+* R')
    (hg : ∀ i, (g i).comp (algebraMap R _) = f) (w : Sp (DualNumber R') ⟶ A.left)
    (t : ∀ i, Sp (DualNumber (Localization.Away (r i))) ⟶ A.left)
    (ht : ∀ i, t i ≫ A.hom = (epsR _).hom ≫ spMap (algebraMap R (Localization.Away (r i))))
    (hw : ∀ i, spMap (Chart.dualMapR (g i)) ≫ t i = w) :
    ∃ u : epsR R ⟶ A, spMap (Chart.dualMapR f) ≫ u.left = w := by sorry
