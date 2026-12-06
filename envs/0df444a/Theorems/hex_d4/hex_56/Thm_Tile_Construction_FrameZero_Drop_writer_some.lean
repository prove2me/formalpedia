-- Prove2me | Theorems.hex_d4.hex_56.Thm_Tile_Construction_FrameZero_Drop_writer_some
-- name    : Tile.Construction.FrameZero.Drop.writer_some
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:48:06.849808+00:00
-- url     : https://prove2.me/theorems/d456db15-0262-4311-9bdf-2f4674a02878
-- title:
--   Lemma writer_some (FrameZero.DropRoute)
-- statement:
--   Auxiliary lemma `Tile.Construction.FrameZero.Drop.writer_some` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.FrameZero.DropRoute`). Source docstring: The actual checked DROP7 writer returns a source occurrence list for every word and public launch. This discharges failure before occurrence indexing. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/DropRoute.lean#L575

import Definitions.hex_2d.hex_c4.Def_Tile_Construction_Prefix_DropSource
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

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeReader (paritySpell)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

theorem writer_some (bits : List Bool) (ox y : Int) (launch : String) :
    ∃ out, writer bits ox y launch = some out := by sorry

end Drop

end FrameZero

end Construction

end Tile

end
