-- Prove2me | Theorems.hex_a6.hex_41.Thm_Tile_Construction_Orientation_SelectHeader_next_member_U5
-- name    : Tile.Construction.Orientation.SelectHeader.next_member_U5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:49:01.782805+00:00
-- url     : https://prove2.me/theorems/a64184f3-d9aa-5fa9-a11b-e1b91572d900
-- title:
--   Lemma next_member_U5 (Orientation.SelectHeader)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectHeader.next_member_U5` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectHeader`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectHeader.lean#L237

import Definitions.hex_3b.hex_c3.Def_Tile_Construction_Orientation_SelectHeader
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem next_member_U5 (k : Fin 4) :
    nextTile k ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by sorry

end SelectHeader

end Orientation

end Construction

end Tile
