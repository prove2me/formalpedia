-- Prove2me | Theorems.hex_52.hex_e9.Thm_Tile_Construction_Prefix_Stock_owner_law
-- name    : Tile.Construction.Prefix.Stock.owner_law
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:35:50.151321+00:00
-- url     : https://prove2.me/theorems/52e9526e-e750-4b47-80d5-c9cd057e4ccb
-- title:
--   Lemma owner_law (Prefix.Stock)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.Stock.owner_law` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.Stock`). Source docstring: **Owner law of the stock**: a pinned row whose face carries code `c` is listed by `ownersN c`. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/Stock.lean#L711

import Definitions.hex_51.hex_c3.Def_Tile_Construction_Prefix_Stock
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stock

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Prefix.StockTail

section Q6

open Tile.Construction.Prefix.StockStation Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.Transition

end Q6

section Probe

open Tile.Construction.Prefix.StockProbe

end Probe

theorem owner_law (i : Nat) (hi : i < nR) (q : Direction 3) (c : Nat)
    (h : faceCode i q = some c) : i ∈ ownersN c q := by sorry

end Stock

end Prefix

end Construction

end Tile
