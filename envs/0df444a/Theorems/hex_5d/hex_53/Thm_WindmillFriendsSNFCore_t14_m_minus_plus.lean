-- Prove2me | Theorems.hex_5d.hex_53.Thm_WindmillFriendsSNFCore_t14_m_minus_plus
-- name    : WindmillFriendsSNFCore.t14_m_minus_plus
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:39:01.846699+00:00
-- url     : https://prove2.me/theorems/5d53345f-f579-5ed9-8df9-a65bf5287394
-- title:
--   T14 m minus plus (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t14_m_minus_plus` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L72-L72

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t14_m_minus_plus (m : Nat) (hm : m >= 2) : (m + 1) - (m - 1) = 2 := by sorry
