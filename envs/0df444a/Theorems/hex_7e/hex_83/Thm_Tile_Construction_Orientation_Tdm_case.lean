-- Prove2me | Theorems.hex_7e.hex_83.Thm_Tile_Construction_Orientation_Tdm_case
-- name    : Tile.Construction.Orientation.Tdm.case
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:00:40.2831+00:00
-- url     : https://prove2.me/theorems/7e837da9-96f7-5d57-af1c-1893ba0b0443
-- title:
--   Lemma case (Orientation.Tdm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Tdm.case` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Tdm`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Tdm.lean#L902

import Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

namespace StationOwner

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

end StationOwner

theorem case : ∀ s : Src, Case s := by sorry

end Tdm

end Orientation

end Construction

end Tile
