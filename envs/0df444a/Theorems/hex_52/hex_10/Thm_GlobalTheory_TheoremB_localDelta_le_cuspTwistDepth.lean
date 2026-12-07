-- Prove2me | Theorems.hex_52.hex_10.Thm_GlobalTheory_TheoremB_localDelta_le_cuspTwistDepth
-- name    : GlobalTheory.TheoremB.localDelta_le_cuspTwistDepth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:06:25.794067+00:00
-- url     : https://prove2.me/theorems/5210e4ab-56cc-5fc2-9713-b6c52224eaf4
-- title:
--   Theorem B: local Delta le cusp Twist Depth
-- statement:
--   The Theorem B construction uses the local Delta le cusp Twist Depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremBOfAdmittedHypotheses.lean#L38-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremBOfAdmittedHypotheses.lean#L38-L57

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisation
import Definitions.hex_05.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldsAtAuxiliaryPrimesStatement
import Definitions.hex_00.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowPlacesSatisfyRowHypothesisAtQAndDStatement
import Definitions.hex_73.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockBoundQdPlacesUniformConstStatement
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoHypothesisGlobalStepAtQdStatement
import Definitions.hex_a2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulLtFinrankCyclotomicAtQAndDStatement
import Definitions.hex_84.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBRamifiedPrimesNeTypePrimesStatement
import Definitions.hex_7c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBLocalDegreeSumBoundsStatement
import Definitions.hex_53.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosingNumericalInequalityTheoremBStatement
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBOfAdmittedHypotheses
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TheoremB

theorem GlobalTheory.TheoremB.localDelta_le_cuspTwistDepth : ∀ (D : D7) (i : D.nd.Loc), (D.nd.l i = D.host.q ∨ D.nd.l i = D.host.d) → D.nd.vdel i ≤ (D.R.t : ℚ) := by sorry
