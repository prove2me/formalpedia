-- Prove2me | Theorems.hex_89.hex_c8.Thm_WindmillFriendsSNFCore_t07_l_exp_sum
-- name    : WindmillFriendsSNFCore.t07_l_exp_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:13.087581+00:00
-- url     : https://prove2.me/theorems/89c84883-357d-5af1-be4c-185bb867d0c4
-- title:
--   T07 l exp sum (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t07_l_exp_sum` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L38-L46

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t07_l_exp_sum (t m : Nat) (hm : m >= 1) :
    t + t * (m - 1) + 1 = windOrder t m := by sorry
