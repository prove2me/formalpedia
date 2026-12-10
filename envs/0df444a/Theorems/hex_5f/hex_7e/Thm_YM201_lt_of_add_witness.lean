-- Prove2me | Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness
-- name    : YM201.lt_of_add_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:37:30.677572+00:00
-- url     : https://prove2.me/theorems/5f7e3c33-4e2a-5c78-b621-f06f21d9646b
-- title:
--   Lt of add witness (ARR-2026-3WT6N7GW4Q9RQ8CC)
-- statement:
--   Formalized theorem `YM201.lt_of_add_witness` from **Universal Wilson Laplacian L^2 Theorem, Audited SU(4) Determinant Moments, and Zero-Seed W_{v16} Mass Gaps for Four-Dimensional D_4 SU(4)--SU(6) Lattice Yang-Mills Theory** (`ARR-2026-3WT6N7GW4Q9RQ8CC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3WT6N7GW4Q9RQ8CC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wilson Laplacian L^2 Theorem, Audited SU(4) Determinant Moments, and Zero-Seed W_{v16} Mass Gaps for Four-Dimensional D_4 SU(4)--SU(6) Lattice Yang-Mi", AIRR.SCIENCE record ARR-2026-3WT6N7GW4Q9RQ8CC, https://airr.science/papers/ARR-2026-3WT6N7GW4Q9RQ8CC/ — src/lean/Core.lean#L23-L24

theorem YM201.lt_of_add_witness {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b := by sorry
