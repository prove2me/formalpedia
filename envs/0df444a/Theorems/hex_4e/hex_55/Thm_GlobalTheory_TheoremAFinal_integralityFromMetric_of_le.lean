-- Prove2me | Theorems.hex_4e.hex_55.Thm_GlobalTheory_TheoremAFinal_integralityFromMetric_of_le
-- name    : GlobalTheory.TheoremAFinal.integralityFromMetric_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:16.188129+00:00
-- url     : https://prove2.me/theorems/4e55ae53-d650-5030-848b-3cbbf6d0a061
-- title:
--   Theorem AFinal: integrality From Metric of le
-- statement:
--   The Theorem AFinal construction uses the integrality From Metric of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingOfEtaleExactDeRhamCrystallineConst.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingOfEtaleExactDeRhamCrystallineConst.lean#L16-L20

import Mathlib
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_58.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MainFinal
import Definitions.hex_48.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleFunctorExactOnLattices
import Definitions.hex_33.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDdREOfIsCrys
import Definitions.hex_14.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankIotaLetter
import Definitions.hex_dc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingOfEtaleExactDeRhamCrystallineConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.TheoremAFinal

theorem GlobalTheory.TheoremAFinal.integralityFromMetric_of_le : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ CA CB CK C : ℝ, 160 ≤ C → ElementDenominator.IntegralityFromMetric D HW F Cm CA CB CK C := by sorry
