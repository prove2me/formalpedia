-- Prove2me | Theorems.hex_97.hex_c7.Thm_FactorialHypergraph_Gpoly_discriminant
-- name    : FactorialHypergraph.Gpoly_discriminant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:34.071273+00:00
-- url     : https://prove2.me/theorems/97c733fd-a4a4-5e01-a85e-9655fda6da6d
-- title:
--   Factorial Hypergraph: Gpoly discriminant
-- statement:
--   **Discriminant 5.**  `4 m G(t) + 5 = (2(a + m t) + 3)²`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L73-L77
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L73-L77

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.Gpoly_discriminant {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) :
    4 * m * Gpoly m a t + 5 = (2 * (a + m * t) + 3) ^ 2 := by sorry
