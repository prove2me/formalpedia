-- Prove2me | Theorems.hex_5a.hex_35.Thm_FactorialHypergraph_Tset_eq_Ico
-- name    : FactorialHypergraph.Tset_eq_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:25:23.524618+00:00
-- url     : https://prove2.me/theorems/5a351826-a538-5bd4-851b-4efd6f33f437
-- title:
--   Factorial Hypergraph: Tset eq Ico
-- statement:
--   `T_{a,m}` is an interval of integers.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L104-L137
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L104-L137

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.Tset_eq_Ico (L m a : ℕ) (hm : 0 < m) :
    Tset L m a =
      Finset.Ico (if a = 0 then 1 else 0) (if a ≤ L then (L - a) / m + 1 else 0) := by sorry
