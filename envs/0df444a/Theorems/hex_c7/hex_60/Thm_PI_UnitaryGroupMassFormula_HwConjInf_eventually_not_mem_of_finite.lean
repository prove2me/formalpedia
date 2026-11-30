-- Prove2me | Theorems.hex_c7.hex_60.Thm_PI_UnitaryGroupMassFormula_HwConjInf_eventually_not_mem_of_finite
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.eventually_not_mem_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:51.7041+00:00
-- url     : https://prove2.me/theorems/c760e1d5-ccc2-45c7-b16e-3eba5bcebf6a
-- title:
--   Hw Conj Inf: eventually not mem of finite
-- statement:
--   The Hw Conj Inf construction uses the eventually not mem of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L9-L13

import Definitions.hex_58.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DetLowUni
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.eventually_not_mem_of_finite {F : Set ℂ} (hF : F.Finite) : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ F := by sorry
