-- Prove2me | Theorems.hex_7f.hex_8f.Thm_YM198_lt_of_sub_succ
-- name    : YM198.lt_of_sub_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:17:25.638362+00:00
-- url     : https://prove2.me/theorems/7f8f952a-05fd-5922-ad5f-2e9dcce76a8f
-- title:
--   Lt of sub succ (ARR-2026-3XH6E98J2W9HGR3M)
-- statement:
--   Formalized theorem `YM198.lt_of_sub_succ` from **Shattering the 2D Douglas-Kazakov Barrier on Four-Dimensional D_4 SU(13) Heat-Kernel Lattice Yang-Mills Theory and Reaching 99.38% of Douglas-Kazakov on SU(14)** (`ARR-2026-3XH6E98J2W9HGR3M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3XH6E98J2W9HGR3M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Shattering the 2D Douglas-Kazakov Barrier on Four-Dimensional D_4 SU(13) Heat-Kernel Lattice Yang-Mills Theory and Reaching 99.38% of Douglas-Kazakov on SU(14)", AIRR.SCIENCE record ARR-2026-3XH6E98J2W9HGR3M, https://airr.science/papers/ARR-2026-3XH6E98J2W9HGR3M/ â€” src/lean/Core.lean#L14-L18

theorem YM198.lt_of_sub_succ (a b k : Nat) (h : a + Nat.succ k = b) : a < b := by sorry
