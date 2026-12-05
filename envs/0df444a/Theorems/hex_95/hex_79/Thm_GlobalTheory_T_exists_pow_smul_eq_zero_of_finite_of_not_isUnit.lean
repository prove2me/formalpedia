-- Prove2me | Theorems.hex_95.hex_79.Thm_GlobalTheory_T_exists_pow_smul_eq_zero_of_finite_of_not_isUnit
-- name    : GlobalTheory.T.exists_pow_smul_eq_zero_of_finite_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:33:26.605303+00:00
-- url     : https://prove2.me/theorems/9579b8a4-915c-59a0-88b5-7b16f17cff54
-- title:
--   T: exists pow smul eq zero of finite of not is Unit
-- statement:
--   The T construction uses the exists pow smul eq zero of finite of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteModuleKilledByPowOfNotIsUnitStatement.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteModuleKilledByPowOfNotIsUnitStatement.lean#L21-L23

import Mathlib
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteModuleKilledByPowOfNotIsUnit
import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientKerIffFullLattices
import Definitions.hex_0d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopDataOfSlotHyps
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteModuleKilledByPowOfNotIsUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option synthInstance.maxHeartbeats 400000
open ReciprocityTheory.Def (Z1 B1 H1)
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pow_smul_eq_zero_of_finite_of_not_isUnit : ∀ (O : Type) [CommRing O] [IsLocalRing O] (lam : O), ¬ IsUnit lam →
    ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], ∃ a : ℕ, ∀ x : X, lam ^ a • x = 0 := by sorry
