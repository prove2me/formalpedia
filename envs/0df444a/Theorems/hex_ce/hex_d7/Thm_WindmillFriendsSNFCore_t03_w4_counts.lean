-- Prove2me | Theorems.hex_ce.hex_d7.Thm_WindmillFriendsSNFCore_t03_w4_counts
-- name    : WindmillFriendsSNFCore.t03_w4_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:37:33.875993+00:00
-- url     : https://prove2.me/theorems/ced7855e-90eb-56ea-b8cb-fe32f796638b
-- title:
--   T03 w4 counts (ARR-2026-4H01PRNPJE89KT44)
-- statement:
--   Formalized theorem `WindmillFriendsSNFCore.t03_w4_counts` from **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindmillFriendsSNFCore.lean` (`ARR-2026-4H01PRNPJE89KT44`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean#L16-L18

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem WindmillFriendsSNFCore.t03_w4_counts :
    windOrder 4 4 = 17 ∧ 4 * 4 * 3 = 48 ∧ 4 * 4 * 5 = 80 ∧
    windOrder 4 5 = 21 ∧ 4 * 5 * 4 = 80 ∧ 4 * 5 * 6 = 120 := by sorry
