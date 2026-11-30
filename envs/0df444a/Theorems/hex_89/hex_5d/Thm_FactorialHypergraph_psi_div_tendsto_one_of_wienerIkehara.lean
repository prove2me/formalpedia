-- Prove2me | Theorems.hex_89.hex_5d.Thm_FactorialHypergraph_psi_div_tendsto_one_of_wienerIkehara
-- name    : FactorialHypergraph.psi_div_tendsto_one_of_wienerIkehara
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:01:26.312384+00:00
-- url     : https://prove2.me/theorems/895dee05-876f-5f28-8d02-ed1ddae30194
-- title:
--   Factorial Hypergraph: psi div tendsto one of wiener Ikehara
-- statement:
--   **The Prime Number Theorem in the `ψ`-form, from Wiener–Ikehara.**
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L313-L333
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L313-L333

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.psi_div_tendsto_one_of_wienerIkehara (hWI : WienerIkeharaTheorem) :
    Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1) := by sorry
