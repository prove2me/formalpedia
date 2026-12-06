-- Prove2me | Theorems.hex_70.hex_76.Thm_Tile_Construction_Prefix_EvenStoreReceivers_store_positive_contact
-- name    : Tile.Construction.Prefix.EvenStoreReceivers.store_positive_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:13:37.568584+00:00
-- url     : https://prove2.me/theorems/7076e7cf-e4d4-5fe4-b9ad-929fb6f0bf41
-- title:
--   Lemma store_positive_contact (Prefix.EvenStoreReceivers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenStoreReceivers.store_positive_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenStoreReceivers`). Source docstring: The exact original full-domain contact target. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStoreReceivers.lean#L1148

import Definitions.hex_12.hex_ea.Def_Tile_Construction_Prefix_EvenRoute
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem store_positive_contact
    (turn : Fin 4) (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (i : Nat) (hi : i < (Tile.Construction.Prefix.EvenRoute.seg s b .store).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Prefix.EvenRoute.cell s b
          (Tile.Construction.Prefix.EvenRoute.segStart s b .store+i)).2) u e) :
    e = Tile.Construction.Family.OwnedFrame.turnJ turn
      (Tile.Construction.Prefix.EvenRoute.inDir s b (Tile.Construction.Prefix.EvenRoute.segStart s
          b .store+i)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Prefix.EvenRoute.cell s b (Tile.Construction.Prefix.EvenRoute.segStart s
            b .store+i+1)).2 ∧
      e.opposite = Tile.Construction.Family.OwnedFrame.turnJ turn
        (Tile.Construction.Prefix.EvenRoute.inDir s b (Tile.Construction.Prefix.EvenRoute.segStart s
            b .store+i+1))) := by sorry

end EvenStoreReceivers

end Prefix

end Construction

end Tile
