-- Prove2me | Theorems.hex_ad.hex_d5.Thm_Tile_Construction_Passes_Delay_StationRegistration_star_station_fibre
-- name    : Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:16:55.277046+00:00
-- url     : https://prove2.me/theorems/add507f6-fa4c-5005-9e1e-6fbd99e287a0
-- title:
--   Lemma star_station_fibre (Passes.Delay.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.StationRegistration`). Source docstring: Exact whole-U* receiver projection for original nonlaunch station wires. The physical frame, full native tile, and the actual receiving face survive the catalogue, fork replacement, old-prefix deletion and repaired-N folds. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StationRegistration.lean#L1419

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Definitions.hex_02.hex_ee.Def_Tile_Construction_Passes_Delay_StationRegistration
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Family.OwnedCore.HeadIn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

theorem star_station_fibre (g : Label) (hg : StationWire g) (hl : NotLaunch g)
    (r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r)) ↔
    ∃u∈Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r u=t := by sorry

end

end StationRegistration

end Delay

end Passes

end Construction

end Tile
