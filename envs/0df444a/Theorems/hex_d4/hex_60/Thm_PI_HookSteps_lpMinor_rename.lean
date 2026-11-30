-- Prove2me | Theorems.hex_d4.hex_60.Thm_PI_HookSteps_lpMinor_rename
-- name    : PI.HookSteps.lpMinor_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:07:27.823641+00:00
-- url     : https://prove2.me/theorems/d4607205-0dc2-432b-95dc-78a1143e830f
-- title:
--   Hook Steps: lp Minor rename
-- statement:
--   The Hook Steps construction uses the lp Minor rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HookLengthBound/HighestWeightLastZero.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HookLengthBound/HighestWeightLastZero.lean#L31-L39

import Definitions.hex_b4.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_DetShiftNormOf
import Definitions.hex_37.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_HighestWeightLastZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open PI PI.HookSteps

theorem PI.HookSteps.lpMinor_rename (n s : ℕ) (h1 h2 : s ≤ n) (h3 h4 : s ≤ n + 1) :
    rename (fun v : Fin n × Fin n => (Fin.castSucc v.1, Fin.castSucc v.2)) (lpMinor ℚ s h1 h2) =
      lpMinor ℚ s h3 h4 := by sorry
