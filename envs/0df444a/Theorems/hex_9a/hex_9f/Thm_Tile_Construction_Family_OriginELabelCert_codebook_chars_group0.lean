-- Prove2me | Theorems.hex_9a.hex_9f.Thm_Tile_Construction_Family_OriginELabelCert_codebook_chars_group0
-- name    : Tile.Construction.Family.OriginELabelCert.codebook_chars_group0
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:31:02.994319+00:00
-- url     : https://prove2.me/theorems/9a9f4c09-a7d6-4879-ab0a-878c9fb8d79c
-- title:
--   Lemma codebook_chars_group0 (Family.OriginELabelCert)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OriginELabelCert.codebook_chars_group0` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OriginELabelCert`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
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

theorem codebook_chars_group0 :
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock0 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock0) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock1 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock1) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock2 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock2) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock3 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock3) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock4 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock4) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock5 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock5) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock6 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock6) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock7 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock7) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock8 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock8) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock9 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock9) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock10 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock10) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock11 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock11) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock12 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock12) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock13 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock13) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock14 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock14) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock15 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock15) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock16 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock16) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock17 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock17) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock18 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock18) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock19 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock19) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock20 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock20) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock21 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock21) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock22 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock22) ∧
    (Tile.Construction.Family.OriginEProbeData.nativeLabelsBlock23 =
    tmap String.ofList Tile.Construction.Family.OriginEProbeData.charsLabelsBlock23) := by sorry

end OriginELabelCert

end Family

end Construction

end Tile
