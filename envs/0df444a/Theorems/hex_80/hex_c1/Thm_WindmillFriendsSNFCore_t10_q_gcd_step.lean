-- Prove2me | Theorems.hex_80.hex_c1.Thm_WindmillFriendsSNFCore_t10_q_gcd_step
-- name    : WindmillFriendsSNFCore.t10_q_gcd_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:38:38.442465+00:00
-- url     : https://prove2.me/theorems/80c1034f-6788-5eab-9186-9b1e3311b157
-- title:
--   T10 q gcd step (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t10_q_gcd_step` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L63-L64

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t10_q_gcd_step (m : Nat) (hm : m >= 2) :
    (2 * m - 1) - (m - 1) = m := by sorry
