-- Prove2me | Theorems.hex_cb.hex_88.Thm_Tile_Construction_Family_OriginELabelCert_ok_r0
-- name    : Tile.Construction.Family.OriginELabelCert.ok_r0
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:35:40.283533+00:00
-- url     : https://prove2.me/theorems/cb886224-192b-40cf-83a4-776bfb1120ec
-- title:
--   Lemma ok_r0 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.ok_r0` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginELabelCert.lean#L310

import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase
import Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

theorem ok_r0 : okT (sub [false] charsTree) = true := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
