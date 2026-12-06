-- Prove2me | Theorems.hex_a0.hex_70.Thm_Tile_Construction_Passes_Fan_Registration_checked_contact
-- name    : Tile.Construction.Passes.Fan.Registration.checked_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:08:33.440174+00:00
-- url     : https://prove2.me/theorems/a070fcc8-f089-5b2d-bc75-9fca8b1ab94f
-- title:
--   Lemma checked_contact (Passes.Fan.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.Registration.checked_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.Registration`). Source docstring: The original structural singleton is applied to the actual full native receiver, never to a tile inferred merely from its input label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Registration.lean#L240

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem checked_contact (side : Fin 4) (current next : FMove)
    (owned : current.2 ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch current.2)
    (currentStock : Dispatch.fanTile side current.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (past : Finset (Position 3)) (out : Direction 3)
    (step : LocalStepOK Tile.Construction.Passes.Fan.Links.refS
        (canonicalIndex Tile.Construction.Passes.Fan.Links.refS.tileSet)
      past ⟨current,out,next⟩)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side current.2) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current.2) :
    (d = out ∧ u = Dispatch.fanTile side next.2) ∨ nbr current.1 d ∈ past := by sorry

end

end Registration

end Fan

end Passes

end Construction

end Tile
