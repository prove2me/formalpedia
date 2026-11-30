-- Prove2me | Theorems.hex_86.hex_64.Thm_O3_anchor_prefix_le_log_overhead
-- name    : O3.anchor_prefix_le_log_overhead
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:52:15.452242+00:00
-- url     : https://prove2.me/theorems/86648015-d1e4-5d71-8f55-951a5395cfae
-- title:
--   O3: anchor prefix le log overhead
-- statement:
--   The controller prefix consists of the initial query plus all anchor
--   observations.  This is the exact bridge from the anchor's ceiling count to the
--   additive term in the frozen wrapper bounds.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L182-L202
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L182-L202

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.anchor_prefix_le_log_overhead (P : AdmissibleInstance d p)
    {observations : OracleTrace d}
    (hcount : observations.length ≤
      1 + Nat.ceil (Real.logb 2 (P.L / P.M0))) :
    ((1 + observations.length : ℕ) : ℝ) ≤
      anchorPrefixConstant * Real.log (Real.exp 1 + P.L / P.M0) := by sorry
