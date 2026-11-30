-- Prove2me | Theorems.hex_80.hex_15.Thm_FactorialHypergraph_sum_factorization_le
-- name    : FactorialHypergraph.sum_factorization_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:35.735613+00:00
-- url     : https://prove2.me/theorems/8015ccbc-0a10-5be4-8511-918e2009287a
-- title:
--   Factorial Hypergraph: sum factorization le
-- statement:
--   For a prime `p ≠ 5`, the total multiplicity of `p` in `∏_{i ∈ E} f(i)`, for any set of
--   indices `E ⊆ [1,N]`, is at most `ρ(p)·(N/(p-1) + log_p f(N))`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L227-L256
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean#L227-L256

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.sum_factorization_le {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (N : ℕ) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 N) :
    ∑ i ∈ E, (fq i).factorization p ≤ rootCount p * (N / (p - 1) + Nat.log p (fq N)) := by sorry
