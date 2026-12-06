-- Prove2me | Theorems.hex_75.hex_6d.Thm_Tile_Construction_Orientation_Delay_StationSupport_native_incoming
-- name    : Tile.Construction.Orientation.Delay.StationSupport.native_incoming
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:52:03.400143+00:00
-- url     : https://prove2.me/theorems/756db9e1-bfb1-5f45-bb74-211d73892e21
-- title:
--   Lemma native_incoming (Orientation.Delay)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Delay.StationSupport.native_incoming` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Delay`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Delay.lean#L882

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

theorem native_incoming (parent child : PhysicalTile 3 Label)
    (j : Fin 4) (d : Direction 3)
    (parent_owned : parent ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (child_owned : child ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (matching : dlyRenderedTile j child
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j d).opposite) =
      dlyRenderedTile j parent ((Tile.Construction.Family.FrameAction.standard String).rotDir j d))
    (present : (dlyRenderedTile j parent
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j d)).isSome = true) :
    child ∈ incomingTiles refDly parent d := by sorry

end StationSupport

end

end Delay

end Orientation

end Construction

end Tile
