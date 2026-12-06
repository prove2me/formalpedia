-- Prove2me | Theorems.hex_d8.hex_03.Thm_Tile_Construction_Passes_Fan_ExcursionCompose_reader_store_excursion_route
-- name    : Tile.Construction.Passes.Fan.ExcursionCompose.reader_store_excursion_route
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:04:57.970478+00:00
-- url     : https://prove2.me/theorems/d803e333-295a-4c9d-a24c-b2bb8b26c965
-- title:
--   Lemma reader_store_excursion_route (Passes.Fan.ExcursionCompose)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.ExcursionCompose.reader_store_excursion_route` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.ExcursionCompose`). Source docstring: Source-order reader, native store, excursion, and first return sentinel. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionCompose.lean#L127

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ExcursionEntrance

open Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Construction.Passes.Fan.ExcursionRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem reader_store_excursion_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,
          changedReturnTile p s b (firstReturnIndex p s b))]) := by sorry

end ExcursionCompose

end Fan

end Passes

end Construction

end Tile
