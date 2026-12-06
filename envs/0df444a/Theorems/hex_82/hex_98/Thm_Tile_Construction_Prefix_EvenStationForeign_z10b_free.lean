-- Prove2me | Theorems.hex_82.hex_98.Thm_Tile_Construction_Prefix_EvenStationForeign_z10b_free
-- name    : Tile.Construction.Prefix.EvenStationForeign.z10b_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:07:27.737677+00:00
-- url     : https://prove2.me/theorems/8298fcf2-3e59-52d5-9456-adc2b10511cb
-- title:
--   Lemma z10b_free (Prefix.EvenStationForeign)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenStationForeign.z10b_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenStationForeign`). Source docstring: **No installed Z10B tile presents an even-station label**, in any frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStationForeign.lean#L449

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem z10b_free (j : Fin 4) : Free EvenNs (InstInv.family (.z10b j)) := by sorry

end EvenStationForeign

end Prefix

end Construction

end Tile
