-- Prove2me | Theorems.hex_a3.hex_1c.Thm_EdenVerified_p22_kaplanYorkeDimension_zero_one
-- name    : EdenVerified.p22_kaplanYorkeDimension_zero_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:50:50.57765+00:00
-- url     : https://prove2.me/theorems/a31cc50d-c770-5c49-ac97-920ba9fff8bf
-- title:
--   Eden Verified: p22 kaplan Yorke Dimension zero one
-- statement:
--   The Eden Verified construction uses the p22 kaplan Yorke Dimension zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1765-L1768
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1765-L1768

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified

theorem EdenVerified.p22_kaplanYorkeDimension_zero_one :
    ∀ {c : ℝ} (hc : 4 < c),
    kaplanYorkeDimension ![2, 0, -2, -2, -c] = 3 := by sorry
