-- Prove2me | Theorems.hex_af.hex_43.Thm_O3_anchor_ceiling_le_log_overhead
-- name    : O3.anchor_ceiling_le_log_overhead
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:36.110325+00:00
-- url     : https://prove2.me/theorems/af438cb1-834b-5d3e-8ae5-e62e64b3ed03
-- title:
--   O3: anchor ceiling le log overhead
-- statement:
--   The O3 construction uses the anchor ceiling le log overhead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L107-L153
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L107-L153

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.anchor_ceiling_le_log_overhead {L M0 : ℝ}
    (hM0 : 0 < M0) (hM0L : M0 ≤ L) :
    (1 + Nat.ceil (Real.logb 2 (L / M0)) : ℕ) ≤
      anchorLogConstant * Real.log (Real.exp 1 + L / M0) := by sorry
