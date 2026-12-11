-- Prove2me | Theorems.hex_cc.hex_80.Thm_OV80_two_pow_succ_gt_add_two
-- name    : OV80.two_pow_succ_gt_add_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:13:41.283509+00:00
-- url     : https://prove2.me/theorems/cc80da28-9600-5524-b4d5-59b9402d2664
-- title:
--   Two pow succ gt add two: Theorem 8 (Single-Distance Ceiling Family Arithmetic Bound, Theorem 3.1(c)):
-- statement:
--   Theorem 8 (Single-Distance Ceiling Family Arithmetic Bound, Theorem 3.1(c)):
--   For every `k ≥ 1`, `k + 2 < 2^(k + 1)` (proving `v2(2^a - 2 - k) - 1 < k` for all
--   `1 ≤ k ≤ 2^a - 3` in the sharp single-distance ceiling family).
--   Axiom audit: `[propext, Quot.sound]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV80.two_pow_succ_gt_add_two` from `lean/OV80_HypercubePST.lean` (`ARR-2026-64PSGFC54F9ZB9EM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean#L468-L482

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem OV80.two_pow_succ_gt_add_two (k : Nat) (hk : k ≥ 1) : k + 2 < 2 ^ (k + 1) := by sorry
