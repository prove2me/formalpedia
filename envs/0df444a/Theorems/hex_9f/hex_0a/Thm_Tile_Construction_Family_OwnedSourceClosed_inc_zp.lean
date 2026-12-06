-- Prove2me | Theorems.hex_9f.hex_0a.Thm_Tile_Construction_Family_OwnedSourceClosed_inc_zp
-- name    : Tile.Construction.Family.OwnedSourceClosed.inc_zp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:51:42.530262+00:00
-- url     : https://prove2.me/theorems/9f0a7a35-7019-5142-8369-8fc9a3707c76
-- title:
--   Lemma inc_zp (Family.OwnedSourceClosed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedSourceClosed.inc_zp` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedSourceClosed`). Source docstring: **The receivers of the fork's launch label are the next LU** (non-final station). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSourceClosed.lean#L454

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_1e.hex_e7.Def_Tile_Construction_Passes_Lift_TypedDriver
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSourceClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Family.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseRecv

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece resetKey)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver luTile nextState)

open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem inc_zp (t : State × Bool × List Bool) :
    incomingTiles Sz (fkS t) zp = {luTile (nextState t.1 t.2.1)} := by sorry

end

end OwnedSourceClosed

end Family

end Construction

end Tile
