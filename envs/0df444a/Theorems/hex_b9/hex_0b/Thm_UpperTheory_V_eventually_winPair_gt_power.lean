-- Prove2me | Theorems.hex_b9.hex_0b.Thm_UpperTheory_V_eventually_winPair_gt_power
-- name    : UpperTheory.V.eventually_winPair_gt_power
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:00.739567+00:00
-- url     : https://prove2.me/theorems/b90b1824-9838-4b90-a631-23756ba0d282
-- title:
--   V: eventually win Pair gt power
-- statement:
--   The V construction uses the eventually win Pair gt power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/bigpair.lean#L6-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/bigpair.lean#L6-L77

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_16.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_bigpair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.eventually_winPair_gt_power :
    ∀ eps J Ct P : ℝ, 0 < eps → 0 < J → ∃ X0 : ℝ, ∀ X ≥ X0, ∀ q d : ℕ, WinPair eps (X ^ (1 / J)) q d →
      2 * X ^ Ct + 1 < (q : ℝ) ∧ 2 * X ^ Ct + 1 < (d : ℝ) ∧ P < (q : ℝ) ∧ P < (d : ℝ) := by sorry
