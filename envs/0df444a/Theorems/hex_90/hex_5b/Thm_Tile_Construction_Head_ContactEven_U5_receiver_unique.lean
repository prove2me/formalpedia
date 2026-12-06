-- Prove2me | Theorems.hex_90.hex_5b.Thm_Tile_Construction_Head_ContactEven_U5_receiver_unique
-- name    : Tile.Construction.Head.ContactEven.U5_receiver_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:42:39.36558+00:00
-- url     : https://prove2.me/theorems/905b66e7-f3cf-5a91-bacf-b4cf6f381d4d
-- title:
--   Lemma U5_receiver_unique (Head.ContactEven)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.ContactEven.U5_receiver_unique` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.ContactEven`). Source docstring: Semantic source-family decomposition of the entire actual U5 stock. Only the direct-even Q6E source owns the opposite fibre. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/ContactEven.lean#L58

import Definitions.hex_b9.hex_b8.Def_Tile_Construction_Head_EvenHeadInstalled
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Head.EvenHeadInstalled

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem U5_receiver_unique (turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : tile (output turn).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel false))) :
    tile = receiver turn := by sorry

end ContactEven

end Head

end Construction

end Tile
