-- Prove2me | Theorems.hex_da.hex_22.Thm_BN_SimpleGraph_one_le_cliqueNum
-- name    : BN.SimpleGraph.one_le_cliqueNum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:26:45.239713+00:00
-- url     : https://prove2.me/theorems/da2250a6-f2ff-5bd7-b706-ceb7bddfba33
-- title:
--   Simple Graph: one le clique Num
-- statement:
--   A graph on a nonempty finite vertex type has clique number at least one.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L35-L41
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Graph.lean#L35-L41

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
set_option autoImplicit true
open BN
variable {V : Type*}
open BN.SimpleGraph
variable [Finite V]

theorem BN.SimpleGraph.one_le_cliqueNum (G : SimpleGraph V) [Nonempty V] :
    1 ≤ G.cliqueNum := by sorry
