-- Prove2me | Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
-- name    : Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:34:03.315447+00:00
-- url     : https://prove2.me/theorems/a16eaacb-d64f-433b-807a-a7132f86f157
-- title:
--   Lemma old_fibre_empty_of_disjoint (FrameZero.ReaderDrop)
-- statement:
--   Auxiliary lemma `Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.FrameZero.ReaderDrop`). Source docstring: The old source writer excludes any query outside its relabel, bridge, and preserved-launch grammar. No source-list evaluation is required. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ReaderDrop.lean#L128

import Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

theorem old_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : Tile.Construction.Labels.DRPString.oldLaunch false ≠ query) :
    Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some query) = ∅ := by sorry

end ReaderDrop

end FrameZero

end Construction

end Tile
