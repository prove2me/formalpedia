-- Prove2me | Theorems.hex_da.hex_2e.Thm_FactorialHypergraph_Gpoly_primitive
-- name    : FactorialHypergraph.Gpoly_primitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:03.329514+00:00
-- url     : https://prove2.me/theorems/da2efea6-625f-5a57-ad3d-343ff2b5192b
-- title:
--   Factorial Hypergraph: Gpoly primitive
-- statement:
--   **Primitivity of `G`.**  No prime divides all three coefficients of `G`; indeed the
--   square of such a prime would divide `(2a+3)² - 4 f(a) = 5`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L81-L99
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L81-L99

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.Gpoly_primitive {m a : ℕ} (_hm : 0 < m) (hdvd : m ∣ fq a) {p : ℕ} (hp : p.Prime)
    (h1 : p ∣ m) (h2 : p ∣ 2 * a + 3) : ¬ (p ∣ fq a / m) := by sorry
