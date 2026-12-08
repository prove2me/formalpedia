-- Prove2me | Theorems.hex_5d.hex_8a.Thm_LineGraphCore_triangular_even_mult_sum
-- name    : LineGraphCore.triangular_even_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:28:41.419759+00:00
-- url     : https://prove2.me/theorems/5d8a74a2-b560-5e3f-9c54-753c9fe16fec
-- title:
--   Triangular even mult sum (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.triangular_even_mult_sum` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L49-L63

theorem LineGraphCore.triangular_even_mult_sum (k : Nat) (hk : 3 ≤ k) :
    let n := 2 * k
    let M := n * (n - 1) / 2
    (n - 2) + (M - 2 * n + 3) + (n - 2) + 1 = M := by sorry
