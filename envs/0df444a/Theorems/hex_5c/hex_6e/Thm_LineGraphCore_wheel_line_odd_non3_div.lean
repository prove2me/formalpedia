-- Prove2me | Theorems.hex_5c.hex_6e.Thm_LineGraphCore_wheel_line_odd_non3_div
-- name    : LineGraphCore.wheel_line_odd_non3_div
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:38:47.728754+00:00
-- url     : https://prove2.me/theorems/5c6eec0e-2286-5a93-9d38-0f5991ec6973
-- title:
--   Wheel line odd non3 div (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.wheel_line_odd_non3_div` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L130-L133

theorem LineGraphCore.wheel_line_odd_non3_div (k : Nat) (hk : 2 ≤ k) :
    2 ∣ (2 * k + 1) - 3 := by sorry
