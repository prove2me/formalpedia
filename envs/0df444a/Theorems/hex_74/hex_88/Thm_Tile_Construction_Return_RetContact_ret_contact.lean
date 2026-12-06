-- Prove2me | Theorems.hex_74.hex_88.Thm_Tile_Construction_Return_RetContact_ret_contact
-- name    : Tile.Construction.Return.RetContact.ret_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:41:32.200317+00:00
-- url     : https://prove2.me/theorems/74885b8a-d55a-54d8-9b7f-3386116c227a
-- title:
--   Lemma ret_contact (Return.RetContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.RetContact.ret_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.RetContact`). Source docstring: **Soundness of `retCheck`**: every positive bond of a RET row with an input assignment, at any frame and side, is its input face, or its successor on the successor's input face: a RET row with its own input assignment, RACE55 `ain0`, or the side gate. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetContact.lean#L379

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_f8.hex_ca.Def_Tile_Construction_Return_RetContact
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.RetContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

set_option linter.constructorNameAsVariable false in
theorem ret_contact (hc : retCheck = true) (i : ℕ) (p : Direction 3) (hp : predOf i = some p)
    (j s : Fin 4) (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (fN j s (inventoryTileAt i)) tile e) :
    (e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i) (rotD j s p) = some label ∧
      tile (rotD j s p).opposite = some label) ∨
    (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧ e.opposite = rotD j s q) ∨
    (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Tile.Construction.Race.Race55Source.xp) ∨
    (tile = Tile.Construction.Frames.FrozenBgateSides.key s j ∧ e.opposite =
        Tile.Construction.Frames.FrozenBgateSides.inputDir s j) := by sorry

end RetContact

end Return

end Construction

end Tile
