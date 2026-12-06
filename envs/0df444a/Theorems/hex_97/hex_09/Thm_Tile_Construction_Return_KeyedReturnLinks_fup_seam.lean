-- Prove2me | Theorems.hex_97.hex_09.Thm_Tile_Construction_Return_KeyedReturnLinks_fup_seam
-- name    : Tile.Construction.Return.KeyedReturnLinks.fup_seam
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:00:02.07003+00:00
-- url     : https://prove2.me/theorems/97099fda-5b20-5c11-8ac2-457f4e358867
-- title:
--   Lemma fup_seam (Return.KeyedReturnLinks)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedReturnLinks.fup_seam` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedReturnLinks`). Source docstring: **(3') FUP seam**: the last cell of the keyed return of the last phase links the LU `(-1,1,1)` of column `0` of the first FUP pass (frame shifted `(0,17,0)`, parity flipped; the FUP-key launch is the FUP.1 LU's `-z` label). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedReturnLinks.lean#L851

import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

theorem fup_seam (root : Root) (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves).length) :
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves)[0]'h0) := by sorry

end KeyedReturnLinks

end Return

end Construction

end Tile
