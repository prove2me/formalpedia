-- Prove2me | Theorems.hex_b3.hex_b5.Thm_FactorialHypergraph_vonMangoldt_sum_div_tendsto_one_of_wienerIkehara
-- name    : FactorialHypergraph.vonMangoldt_sum_div_tendsto_one_of_wienerIkehara
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:15.437036+00:00
-- url     : https://prove2.me/theorems/b3b55d82-969d-51f0-8a98-02ef65ae929e
-- title:
--   Factorial Hypergraph: von Mangoldt sum div tendsto one of wiener Ikehara
-- statement:
--   Wiener–Ikehara applied to the von Mangoldt function (via mathlib's analytic
--   continuation of `-ζ'/ζ` past `s = 1`) gives `∑_{n < x} Λ n ∼ x`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L294-L310
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean#L294-L310

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem FactorialHypergraph.vonMangoldt_sum_div_tendsto_one_of_wienerIkehara (hWI : WienerIkeharaTheorem) :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.range ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) / x)
      atTop (nhds 1) := by sorry
