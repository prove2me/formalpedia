-- Prove2me | Theorems.hex_7a.hex_5a.Thm_Tile_Construction_Passes_Fup_Links_segments_path
-- name    : Tile.Construction.Passes.Fup.Links.segments_path
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:02:22.171923+00:00
-- url     : https://prove2.me/theorems/7a5abf0d-168e-5ae0-9dcf-70a02a977720
-- title:
--   Lemma segments_path (Passes.Fup.Links)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fup.Links.segments_path` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fup.Links`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Links.lean#L531

import Definitions.hex_c7.hex_d8.Def_Tile_Construction_Passes_Fup_Links
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

section Root

variable (root : Root)

theorem segments_path (pass : Fin 9) :
    PathTo (segments root pass)
      (phi root.side (root.fupFrame pass)
        (rawAt 0 ((-1 : ℤ), (8 : ℤ), (6 : ℤ),
          Tile.Construction.Passes.Fup.RouteTables.headRow pass (root.fupParity pass)))) := by sorry

end Root

end Links

end Fup

end Passes

end Construction

end Tile
