-- Prove2me | Theorems.hex_ca.hex_3b.Thm_Tile_Construction_Select_Select_BF3e_out_side
-- name    : Tile.Construction.Select.Select.BF3e.out_side
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:35:08.205792+00:00
-- url     : https://prove2.me/theorems/ca3b70b4-a550-4714-8fab-207c24d40b7c
-- title:
--   Lemma out_side (Select.BF3eOut)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.Select.BF3e.out_side` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.BF3eOut`). Source docstring: **The side-`3` OUT code table against the side-`0` one** (`Data.outSideB`): past the two digits the codes are those of `BF.outCode` with the digit value relabelled, at the same table states, outside `diffStates`; the codes before the second digit pass the symbol and end checks. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3eOut.lean#L53

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_14.hex_bd.Def_Tile_Construction_Select_BF3eInstance
import Definitions.hex_33.hex_2a.Def_Tile_Construction_Select_BF3eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
import Init.Core
import Init.Data.List.Basic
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side :
    Data.outSideB 3 diffStates data keyBterm (outCodeOf outCode) (outCodeOf BF.outCode) =
      true := by sorry

end BF3e

end Select

end Select

end Construction

end Tile
