-- Prove2me | Theorems.hex_8e.hex_32.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group4
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:06.693192+00:00
-- url     : https://prove2.me/theorems/8e32902a-806b-40f6-9894-b7b48ffce090
-- title:
--   Lemma codebook_chars_group4 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group4` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginELabelCert.lean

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

theorem codebook_chars_group4 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock96 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock96) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock97 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock97) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock98 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock98) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock99 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock99) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock100 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock100) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock101 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock101) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock102 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock102) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock103 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock103) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock104 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock104) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock105 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock105) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock106 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock106) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock107 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock107) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock108 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock108) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock109 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock109) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock110 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock110) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock111 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock111) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock112 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock112) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock113 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock113) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock114 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock114) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock115 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock115) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock116 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock116) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock117 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock117) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock118 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock118) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock119 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock119) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
