-- Prove2me | Theorems.hex_75.hex_4c.Thm_FactorialHypergraph_legendreSym_five_eq_chi5
-- name    : FactorialHypergraph.legendreSym_five_eq_chi5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:09:16.585141+00:00
-- url     : https://prove2.me/theorems/754c6c20-9dc7-5a40-befb-48a396f5cfee
-- title:
--   Factorial Hypergraph: legendre Sym five eq chi5
-- statement:
--   The Legendre symbol `(n/5)`, as a real number, is `χ₅(n)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L67-L73
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MertensRoots.lean#L67-L73

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.legendreSym_five_eq_chi5 (n : ℕ) : ((legendreSym 5 n : ℤ) : ℝ) = chi5 n := by sorry
