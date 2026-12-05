-- Prove2me | Theorems.hex_4f.hex_ee.Thm_GlobalTheory_ArcCM_FinLoc_exists_lift
-- name    : GlobalTheory.ArcCM.FinLoc.exists_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:50.307224+00:00
-- url     : https://prove2.me/theorems/4feea36f-a183-5aeb-81d1-e92b4fcaa976
-- title:
--   Fin Loc: exists lift
-- statement:
--   The Fin Loc construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LocalArcIntegralityOfCmNormalisedTrivialisation.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/LocalArcIntegralityOfCmNormalisedTrivialisation.lean#L99-L107

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_9a.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumStatement
import Definitions.hex_9f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFinSiteNormEqZpowSiteAlg
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcBasisBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_fb.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNumberFieldFunctionalBoundedCompExtension
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsValuationSubringComplexComapValEq
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FinLocalAtOfIntModel
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInOverValuationRing
import Definitions.hex_d4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsKeyIntegral
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRangeOfLetBC
import Definitions.hex_12.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DiscrMulXiIntegral
import Definitions.hex_8f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianLetterIntegral
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LocalArcIntegralityOfCmNormalisedTrivialisation
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_d4.Thm_GlobalTheory_ArcQ_ExFr_exists_lift
import Theorems.hex_b0.hex_5b.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_exists_lift
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_BasisUniv_exists_lift
import Theorems.hex_2b.hex_94.Thm_GlobalTheory_CM_LieGlue_exists_lift
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_6e.hex_b8.Thm_GlobalTheory_LetterDenom_exists_lift
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_5d.hex_8a.Thm_GlobalTheory_Reg_ChartInhab_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.FinLoc
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.ArcCM.FinLoc.exists_lift {T : CDVR} {R : Type} [CommRing R] (f : R →+* T.Fr)
    (h : ∀ x, f x ∈ Set.range (algebraMap T.V T.Fr)) : ∃ g : R →+* T.V, ∀ x, algebraMap T.V T.Fr (g x) = f x := by sorry
