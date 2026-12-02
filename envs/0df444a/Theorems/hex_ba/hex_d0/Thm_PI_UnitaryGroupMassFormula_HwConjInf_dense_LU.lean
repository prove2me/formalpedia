-- Prove2me | Theorems.hex_ba.hex_d0.Thm_PI_UnitaryGroupMassFormula_HwConjInf_dense_LU
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.dense_LU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:01.758003+00:00
-- url     : https://prove2.me/theorems/bad0cc02-213c-49c1-92d2-edf5a3580d60
-- title:
--   Hw Conj Inf: dense LU
-- statement:
--   The Hw Conj Inf construction uses the dense LU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/GLDense.lean#L26-L42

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

theorem PI.UnitaryGroupMassFormula.HwConjInf.dense_LU {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), (g + x • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 ∧
      ∃ L U : Matrix (Fin n) (Fin n) ℂ, LowUni L ∧ UpTri U ∧ g + x • (1 : Matrix (Fin n) (Fin n) ℂ) = L * U := by sorry
