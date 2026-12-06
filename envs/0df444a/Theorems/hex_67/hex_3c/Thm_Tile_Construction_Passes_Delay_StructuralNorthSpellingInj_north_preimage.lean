-- Prove2me | Theorems.hex_67.hex_3c.Thm_Tile_Construction_Passes_Delay_StructuralNorthSpellingInj_north_preimage
-- name    : Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:09:21.918816+00:00
-- url     : https://prove2.me/theorems/673c3a00-36c5-4b5e-89bb-896c39952325
-- title:
--   Lemma north_preimage (Passes.Delay.NorthSupportSpelling)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.StructuralNorthSpellingInj.north_preimage` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.NorthSupportSpelling`). Source docstring: A north query has only its corresponding typed north preimage. This is not a global inverse for the full label alphabet. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/NorthSupportSpelling.lean#L230

import Definitions.hex_39.hex_4c.Def_Tile_Construction_Passes_Delay_Spelling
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

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

end Tile.Construction.Passes.Delay.StructuralNorthSpellingTags

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.WestSpelling (paritySpell bitSpell)

open Tile.Construction.Passes.Delay.SpellingFields

end Tile.Construction.Passes.Delay.StructuralNorthSpellingFields

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Construction.Passes.Delay.SpellingFields

end Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralNorthSpellingInj

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.NorthSpelling

theorem north_preimage (g : Label) (μ : Mode) (a : NorthPort)
    (h : Tile.Construction.Passes.Delay.Spelling.spell g = spell μ a) : g = .north μ a := by sorry

end StructuralNorthSpellingInj

end Delay

end Passes

end Construction

end Tile
