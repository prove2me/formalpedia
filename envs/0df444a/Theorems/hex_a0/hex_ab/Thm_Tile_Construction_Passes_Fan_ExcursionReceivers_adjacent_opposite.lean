-- Prove2me | Theorems.hex_a0.hex_ab.Thm_Tile_Construction_Passes_Fan_ExcursionReceivers_adjacent_opposite
-- name    : Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:52:55.680808+00:00
-- url     : https://prove2.me/theorems/a0abab47-b66e-4626-84ed-b8ae449a8225
-- title:
--   Lemma adjacent_opposite (Passes.Fan.ExcursionReceivers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.ExcursionReceivers`). Source docstring: The next polyline vertex sees the selected edge on its incoming face. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionReceivers.lean#L96

import Definitions.hex_69.hex_87.Def_Tile_Construction_Passes_Fan_Station
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Fan.StructuralExcursion

theorem adjacent_opposite (w : Output) (i : Fin (excursionPoints w).length)
    (hi : i.val + 1 < (excursionPoints w).length) :
    (toward (excursionPoint w i) (successor w i)).opposite =
      toward (excursionPoint w ⟨i.val + 1,hi⟩) (predecessor w ⟨i.val + 1,hi⟩) := by sorry

end ExcursionReceivers

end Fan

end Passes

end Construction

end Tile
