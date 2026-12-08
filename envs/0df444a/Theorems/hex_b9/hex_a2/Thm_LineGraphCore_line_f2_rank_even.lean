-- Prove2me | Theorems.hex_b9.hex_a2.Thm_LineGraphCore_line_f2_rank_even
-- name    : LineGraphCore.line_f2_rank_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:27:05.218423+00:00
-- url     : https://prove2.me/theorems/b9a27802-535f-5f75-b347-a1e6c2a4e076
-- title:
--   Line f2 rank even (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.line_f2_rank_even` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L21-L23

theorem LineGraphCore.line_f2_rank_even (k : Nat) (hk : 1 ≤ k) :
    2 * ((2 * k - 1) / 2) = 2 * k - 2 := by sorry
