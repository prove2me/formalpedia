-- Prove2me | Theorems.hex_87.hex_0c.Thm_FactorialHypergraph_pow_div_exp_le_factorial
-- name    : FactorialHypergraph.pow_div_exp_le_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:25:53.382353+00:00
-- url     : https://prove2.me/theorems/870c8f86-1265-5139-8ce8-f8632d406657
-- title:
--   Factorial Hypergraph: pow div exp le factorial
-- statement:
--   `nⁿ / eⁿ ≤ n!`, an elementary consequence of `nⁿ/n! ≤ eⁿ`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L16-L31
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Estimates.lean#L16-L31

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.pow_div_exp_le_factorial (n : ℕ) :
    ((n : ℝ) ^ n) / Real.exp n ≤ (n.factorial : ℝ) := by sorry
