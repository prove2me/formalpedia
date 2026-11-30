-- Prove2me | Theorems.hex_d1.hex_43.Thm_PI_UnitaryGroupMassFormula_BridgeRealK_mul_jm_apply
-- name    : PI.UnitaryGroupMassFormula.BridgeRealK.mul_jm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:33:39.960039+00:00
-- url     : https://prove2.me/theorems/d14364cf-feff-53ff-b295-1c33d1978312
-- title:
--   Bridge Real K: mul jm apply
-- statement:
--   The Bridge Real K construction uses the mul jm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RealFieldComparison/JmMulApply.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RealFieldComparison/JmMulApply.lean#L25-L27

import Mathlib
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_00.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RealFieldComparison_JmMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BridgeRealK
open Matrix

theorem PI.UnitaryGroupMassFormula.BridgeRealK.mul_jm_apply {n : ℕ} (ε : Fin n → Bool) (k : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (k * Formalism.REAL.Jm ε) a b = k a b * (if ε b then (1 : ℂ) else -1) := by sorry
