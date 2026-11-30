-- Prove2me | Theorems.hex_bb.hex_a8.Thm_FactorialHypergraph_exists_progression
-- name    : FactorialHypergraph.exists_progression
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:56.158597+00:00
-- url     : https://prove2.me/theorems/bba87655-b19e-5f27-874f-d9565899db1f
-- title:
--   Factorial Hypergraph: exists progression
-- statement:
--   **Arithmetic core.**  For `L ≥ 3` and a rainbow edge cover `C`, all the integers in a
--   single arithmetic progression of modulus `P = M(C)·W` starting just above `2·L!` are
--   `L`-rough and have all their factorial differences composite.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L75-L159
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L75-L159

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}

theorem FactorialHypergraph.exists_progression (hL : 3 ≤ L) (C : RainbowCover L) :
    ∃ base : ℕ, 2 * L.factorial < base ∧
      base ≤ 2 * L.factorial + 2 * (C.modulus * primorial L) ∧
      ∀ j : ℕ, base + j * (C.modulus * primorial L) ≤ (L + 1).factorial →
        base + j * (C.modulus * primorial L) ∈ goodSet L := by sorry
