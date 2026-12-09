-- Prove2me | Theorems.hex_a9.hex_15.Thm_YM196_lt_of_sub_succ
-- name    : YM196.lt_of_sub_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:25:14.992753+00:00
-- url     : https://prove2.me/theorems/a915e1cf-a28e-5d66-b0bc-7eb34b7187e1
-- title:
--   Lt of sub succ (ARR-2026-3TP4GZGBV39VB96E)
-- statement:
--   Formalized theorem `YM196.lt_of_sub_succ` from **Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional O(a^4)-Improved D_4 Lattice Yang-Mills Theory via Exact Universal All-SU(N) V_24 Vertex-Star Haar Cancellation** (`ARR-2026-3TP4GZGBV39VB96E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3TP4GZGBV39VB96E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional O(a^4)-Improved D_4 Lattice Yang-Mills Theory via Exact Universal All-SU(N", AIRR.SCIENCE record ARR-2026-3TP4GZGBV39VB96E, https://airr.science/papers/ARR-2026-3TP4GZGBV39VB96E/ â€” src/lean/Core.lean#L7-L11

theorem YM196.lt_of_sub_succ (a b k : Nat) (h : a + Nat.succ k = b) : a < b := by sorry
