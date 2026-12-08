-- Prove2me | Theorems.hex_b9.hex_d5.Thm_LineGraphCore_wheel_line_mod6_0_sum
-- name    : LineGraphCore.wheel_line_mod6_0_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:38:25.587915+00:00
-- url     : https://prove2.me/theorems/b9d5b71d-92ac-5e09-a02a-d7cf6ec76e26
-- title:
--   Wheel line mod6 0 sum (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.wheel_line_mod6_0_sum` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L122-L124

theorem LineGraphCore.wheel_line_mod6_0_sum (r : Nat) (hr : 1 ≤ r) :
    (6 * r) + (6 * r - 3) + 1 + 2 = 2 * (6 * r) := by sorry
