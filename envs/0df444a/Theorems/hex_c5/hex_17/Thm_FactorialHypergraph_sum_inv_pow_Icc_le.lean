-- Prove2me | Theorems.hex_c5.hex_17.Thm_FactorialHypergraph_sum_inv_pow_Icc_le
-- name    : FactorialHypergraph.sum_inv_pow_Icc_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:09.14223+00:00
-- url     : https://prove2.me/theorems/c51779bf-c361-484a-bac1-a35426ee7845
-- title:
--   Factorial Hypergraph: sum inv pow Icc le
-- statement:
--   `∑_{k = 2}^{M} x^{-k} ≤ 1/(x(x-1))` for `x ≥ 2`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L91-L112
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensLower.lean#L91-L112

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_inv_pow_Icc_le {x : ℝ} (hx : 2 ≤ x) (M : ℕ) :
    ∑ k ∈ Finset.Icc 2 M, (x ^ k)⁻¹ ≤ (x * (x - 1))⁻¹ := by sorry
