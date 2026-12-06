-- Prove2me | Theorems.hex_d2.hex_8c.Thm_Tile_Construction_Select_OwnClearance_station_ne_receiver
-- name    : Tile.Construction.Select.OwnClearance.station_ne_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:04:23.114746+00:00
-- url     : https://prove2.me/theorems/d28c89bf-62ed-5953-b67e-ec1190b99cbe
-- title:
--   Lemma station_ne_receiver (Select.OwnClearance)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.OwnClearance.station_ne_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.OwnClearance`). Source docstring: Every native even SELECT station misses every own receiver role. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OwnClearance.lean#L642

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.OwnClearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem station_ne_receiver (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) (r : ReceiverRole hcode hseed context) :
    role.position ≠ r.move.1 := by sorry

end

end OwnClearance

end Select

end Construction

end Tile
