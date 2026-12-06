-- Prove2me | Theorems.hex_5c.hex_49.Thm_Tile_Construction_Family_OwnedBaseRecv_baseOwned
-- name    : Tile.Construction.Family.OwnedBaseRecv.baseOwned
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:21:58.851474+00:00
-- url     : https://prove2.me/theorems/5c49f9cb-e2a4-5ba1-9bb6-838544e5e741
-- title:
--   Lemma baseOwned (Family.OwnedBaseRecv)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedBaseRecv.baseOwned` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedBaseRecv`). Source docstring: **The owned receiver law inside the typed Z10B base, on the station routes.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedBaseRecv.lean#L475

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_b0.hex_69.Def_Tile_Construction_Family_OwnedStation
import Definitions.hex_33.hex_58.Def_Tile_Construction_Prefix_PrefixeTypedOff
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseRecv

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

noncomputable section

section NoRes

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.Backwrite (backwritePiece backwriteTile)

open Tile.Construction.Family.OwnedStation (PureN)

end NoRes

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem baseOwned : BaseOwned := by sorry

end

end OwnedBaseRecv

end Family

end Construction

end Tile
