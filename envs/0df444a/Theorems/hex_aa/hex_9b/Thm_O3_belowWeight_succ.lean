-- Prove2me | Theorems.hex_aa.hex_9b.Thm_O3_belowWeight_succ
-- name    : O3.belowWeight_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:49.726335+00:00
-- url     : https://prove2.me/theorems/aa9bd54d-9cad-5b52-be53-6dedf4793cfd
-- title:
--   O3: below Weight succ
-- statement:
--   The O3 construction uses the below Weight succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L138-L148
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L138-L148

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowWeight_succ {M tau : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    belowWeight M tau (k + 1) = belowWeight M tau k / (1 - tau) := by sorry
