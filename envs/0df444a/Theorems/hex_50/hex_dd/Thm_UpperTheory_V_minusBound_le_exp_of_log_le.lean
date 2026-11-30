-- Prove2me | Theorems.hex_50.hex_dd.Thm_UpperTheory_V_minusBound_le_exp_of_log_le
-- name    : UpperTheory.V.minusBound_le_exp_of_log_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:12.229771+00:00
-- url     : https://prove2.me/theorems/50dd6fbc-14f4-42b0-a4e7-ded349e22e27
-- title:
--   V: minus Bound le exp of log le
-- statement:
--   The V construction uses the minus Bound le exp of log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/minusle.lean#L6-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/minusle.lean#L6-L75

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_minusle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.minusBound_le_exp_of_log_le :
    ∀ (C : ℝ) (o : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N t : ℕ) (W : ℝ), 1 ≤ N → 1 ≤ t → n ≤ N → Real.log ((N : ℝ) * t) ≤ 2 * W →
      minusBound C o n N t ≤ K * Real.exp (8 * W) := by sorry
