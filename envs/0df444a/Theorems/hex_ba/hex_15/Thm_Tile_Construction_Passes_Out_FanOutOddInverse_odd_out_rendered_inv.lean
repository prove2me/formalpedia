-- Prove2me | Theorems.hex_ba.hex_15.Thm_Tile_Construction_Passes_Out_FanOutOddInverse_odd_out_rendered_inv
-- name    : Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_rendered_inv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:07.053626+00:00
-- url     : https://prove2.me/theorems/ba150d1b-5857-5989-88c8-b2eb1822ba47
-- title:
--   Lemma odd_out_rendered_inv (Passes.Out.WholeReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.FanOutOddInverse.odd_out_rendered_inv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.WholeReceiver`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/WholeReceiver.lean#L595

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.FanOutGateWhole

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.OutGateString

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

end Tile.Construction.Passes.Out.FanOutOwner

namespace Tile.Construction.Passes.Out.FanOutEven

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Select.Select

open Tile.Construction.Labels.SelExhaustion (tab σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Out.FanOutOwner (launchLabel)

open Tile.Construction.Select.Fibres (StockLabel)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

end Tile.Construction.Passes.Out.FanOutEven

namespace Tile.Construction.Passes.Out.FanOutOddInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

theorem odd_out_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Passes.Fan.String.labelName side (.bfLaunch true)))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Passes.Fan.OutGateString.installedOutLU side true := by sorry

end FanOutOddInverse

end Out

end Passes

end Construction

end Tile
