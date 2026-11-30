-- Prove2me | Theorems.hex_9f.hex_85.Thm_PI_UnitaryGroupMassFormula_HwConjInf_isUnit_det_one_sub
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.isUnit_det_one_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:12:52.269704+00:00
-- url     : https://prove2.me/theorems/9f854acf-866e-4d19-8e0c-0651082792f0
-- title:
--   Hw Conj Inf: is Unit det one sub
-- statement:
--   The Hw Conj Inf construction uses the is Unit det one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/CayMulConjTranspose.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/CayMulConjTranspose.lean#L37-L40

import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.isUnit_det_one_sub {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) : IsUnit (1 - X).det := by sorry
