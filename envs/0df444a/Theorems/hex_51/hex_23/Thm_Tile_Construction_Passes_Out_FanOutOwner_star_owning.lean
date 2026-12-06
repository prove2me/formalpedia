-- Prove2me | Theorems.hex_51.hex_23.Thm_Tile_Construction_Passes_Out_FanOutOwner_star_owning
-- name    : Tile.Construction.Passes.Out.FanOutOwner.star_owning
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:21:21.765064+00:00
-- url     : https://prove2.me/theorems/5123797b-03b9-5754-b89e-99a3469210aa
-- title:
--   Lemma star_owning (Passes.Out.WholeReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.FanOutOwner.star_owning` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.WholeReceiver`). Source docstring: Exact same U* receiver, exact original CBP side. ForeignBF is too coarse to exclude H.out and is not used for that step. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/WholeReceiver.lean#L207

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Labels.StringReplaceCertificate

attribute [local irreducible] Tile.Construction.Family.SelectSpelling.evenTemplates
  Tile.Construction.Family.SelectSpelling.oddTemplates
      Tile.Construction.Family.SelectSpelling.stationNames
  Tile.Construction.Family.SelectSpelling.keyNames
      Tile.Construction.Family.SelectSpelling.evenPrivate
  Tile.Construction.Family.SelectSpelling.oddPrivate

end Tile.Construction.Passes.Out.FanOutGateWhole

namespace Tile.Construction.Passes.Out.FanOutOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem star_owning (side : Fin 4) (q : Bool) (u : PhysicalTile 3 String)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u zm = some (launchLabel side q)) :
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by sorry

end FanOutOwner

end Out

end Passes

end Construction

end Tile
