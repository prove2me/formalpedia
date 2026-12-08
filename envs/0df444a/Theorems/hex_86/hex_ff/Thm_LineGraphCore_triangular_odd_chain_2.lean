-- Prove2me | Theorems.hex_86.hex_ff.Thm_LineGraphCore_triangular_odd_chain_2
-- name    : LineGraphCore.triangular_odd_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:31:54.695584+00:00
-- url     : https://prove2.me/theorems/86ff01d9-16e0-507d-87e2-71653ce7be57
-- title:
--   Triangular odd chain 2 (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.triangular_odd_chain_2` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L72-L75

theorem LineGraphCore.triangular_odd_chain_2 (n : Nat) :
    2 * (n - 4) ∣ 2 * (n - 2) * (n - 4) := by sorry
