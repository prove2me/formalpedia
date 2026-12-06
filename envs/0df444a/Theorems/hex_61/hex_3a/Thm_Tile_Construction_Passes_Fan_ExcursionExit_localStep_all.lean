-- Prove2me | Theorems.hex_61.hex_3a.Thm_Tile_Construction_Passes_Fan_ExcursionExit_localStep_all
-- name    : Tile.Construction.Passes.Fan.ExcursionExit.localStep_all
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:04:04.824411+00:00
-- url     : https://prove2.me/theorems/613afa6e-d757-4462-b43c-2834020deb42
-- title:
--   Lemma localStep_all (Passes.Fan.ExcursionExit)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.ExcursionExit.localStep_all` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.ExcursionExit`). Source docstring: A local excursion step includes the final native-return handoff. The only non-route glue faces its placed predecessor. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ExcursionExit.lean#L464

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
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

namespace Tile.Construction.Passes.Fan.ExcursionExit

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.ATAM

open Tile.Construction.Passes.Fan.ExcursionReceivers

theorem localStep_all (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (q : Position 3) (occupied : Finset (Position 3))
    (hnext : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)) ∉ occupied)
    (hprev : nbr q (toward (excursionPoint (output s b) i)
      (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i)) ∈ occupied) :
    LocalStepOK S (canonicalIndex S.tileSet) occupied
      ⟨(q,excursionTile p s b i),
        toward (excursionPoint (output s b) i)
            (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i),
        (nbr q (toward (excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i)),
              nextTile p s b i)⟩ := by sorry

end ExcursionExit

end Fan

end Passes

end Construction

end Tile
