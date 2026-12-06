-- Prove2me | Theorems.hex_86.hex_bf.Thm_Tile_Construction_Prefix_StationContact_star_out
-- name    : Tile.Construction.Prefix.StationContact.star_out
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:30:42.640187+00:00
-- url     : https://prove2.me/theorems/86bfc8ce-4e85-5022-a9a2-aab5694b409c
-- title:
--   Lemma star_out (Prefix.StationContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StationContact.star_out` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StationContact`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationContact.lean#L297

import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

noncomputable section

theorem star_out (turn : Fin 4) (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn (outDir s b k)).opposite =
      frameTile turn ((route s b)[k]).2 (turnJ turn (outDir s b k))) :
    x = frameTile turn ((route s b)[k + 1]).2 := by sorry

end

end StationContact

end Prefix

end Construction

end Tile
