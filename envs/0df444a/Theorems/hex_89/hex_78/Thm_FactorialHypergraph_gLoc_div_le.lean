-- Prove2me | Theorems.hex_89.hex_78.Thm_FactorialHypergraph_gLoc_div_le
-- name    : FactorialHypergraph.gLoc_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:25.729351+00:00
-- url     : https://prove2.me/theorems/89787d74-62ac-5c2f-949b-942511bff676
-- title:
--   Factorial Hypergraph: g Loc div le
-- statement:
--   `gLoc p/(p-1) ≤ 2/p + 9/p²` for every prime `p` with `χ₅(p) = 1` (all such primes are
--   `≥ 11`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L186-L194
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L186-L194

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.gLoc_div_le {p : ℕ} (hp : p.Prime) (hchi : p % 5 = 1 ∨ p % 5 = 4) :
    gLoc p / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) + 9 / (p : ℝ) ^ 2 := by sorry
