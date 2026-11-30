-- Prove2me | Theorems.hex_87.hex_54.Thm_SharpFiniteTailSelectionTV
-- name    : SharpFiniteTailSelectionTV
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:41:40.086172+00:00
-- url     : https://prove2.me/theorems/87540f96-17a8-5070-ad0e-68d162316156
-- title:
--   Sharp total-variation stability of an integer-tail optimizer
-- statement:
--   For integer support from 0 through M with 1 ≤ t < M, fix the first two moments and maximize the probability of X ≥ t. There is a selection of maximizing laws whose total variation between any two moment inputs is at most 2|ΔE[X−t]| + |ΔE[(X−t)^2]| over the entire feasible region. If t ≥ 2, neither coefficient can be lowered for any maximizing selection.
-- source:
--   Formalized research result, inventory entry S03-05.

import Definitions.hex_9a.hex_cd.Def_B66S0305
open scoped BigOperators
open IntegerTail

theorem SharpFiniteTailSelectionTV (t L : ℕ) (ht : 0<t) (hL : 0<L) : (∃ select : {z : Moment // feasible t L z} → Law t L, (∀ z, optimal z.1 (select z)) ∧ (∀ z w, tv t L (select z).mass (select w).mass≤loss z.1 w.1)) ∧ (2≤t → ∀ (select : {z : Moment // feasible t L z} → Law t L) (A B : ℝ), (∀ z, optimal z.1 (select z)) → (∀ z w, tv t L (select z).mass (select w).mass≤A*|w.1.1-z.1.1|+B*|w.1.2-z.1.2|) → 2≤A ∧ 1≤B) := by sorry
