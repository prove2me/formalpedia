-- Prove2me | Theorems.hex_b8.hex_6b.Thm_WindmillFriendsSNFCore_t06_a_d_exp_sum
-- name    : WindmillFriendsSNFCore.t06_a_d_exp_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:04.451622+00:00
-- url     : https://prove2.me/theorems/b86be94c-1f62-5b07-a6a3-bfadbd2892c3
-- title:
--   T06 a d exp sum (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t06_a_d_exp_sum` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L30-L36

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t06_a_d_exp_sum (t m : Nat) (ht : t >= 2) (hm : m >= 1) :
    (t * m - t + 2) + (t - 2) + 1 = windOrder t m := by sorry
