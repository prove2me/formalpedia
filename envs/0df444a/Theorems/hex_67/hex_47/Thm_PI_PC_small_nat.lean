-- Prove2me | Theorems.hex_67.hex_47.Thm_PI_PC_small_nat
-- name    : PI.PC.small_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:48:57.673505+00:00
-- url     : https://prove2.me/theorems/6747cbc1-544c-57c7-b2a9-2b280b344bea
-- title:
--   PC: small nat
-- statement:
--   The PC construction uses the small nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChebyshevPrimeBounds/CountSuccLe.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ChebyshevPrimeBounds/CountSuccLe.lean#L93-L102

import Mathlib
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_PrimeCount
import Definitions.hex_f1.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PrimeCountBoundOf
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_SmallLoop
import Definitions.hex_71.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_CountSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PC
open Real

theorem PI.PC.small_nat (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 131072) :
    (Nat.count Nat.Prime (m + 1) : ℝ) * log m < 1.26 * m := by sorry
