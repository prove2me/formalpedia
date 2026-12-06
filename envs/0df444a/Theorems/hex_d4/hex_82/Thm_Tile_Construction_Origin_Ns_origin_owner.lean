-- Prove2me | Theorems.hex_d4.hex_82.Thm_Tile_Construction_Origin_Ns_origin_owner
-- name    : Tile.Construction.Origin.Ns.origin_owner
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:19:04.605044+00:00
-- url     : https://prove2.me/theorems/d482877c-bc4b-57ac-a93b-991984588b5d
-- title:
--   Lemma origin_owner (Origin.Ns)
-- statement:
--   Auxiliary lemma `Tile.Construction.Origin.Ns.origin_owner` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Origin.Ns`). Source docstring: **Every U\* tile presenting an ORIGIN label, on any face, is an ORIGIN tile**: a probe/race or RET/CD′ tile of some frame, the seal of some frame, or the gate of some frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/Ns.lean#L179

import Definitions.hex_f1.hex_ed.Def_Tile_Construction_Origin_Ns_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Origin.Ns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

section Star

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

end Star

attribute [local irreducible] E N starInventory Tile.Construction.Family.Inventory.stock

theorem origin_owner (B : PhysicalTile 3 String) (hB : B ∈ starInventory.stock)
    (e : Direction 3) (L : String) (hBe : B e = some L) (hL : WNs L) :
    ∃ j : Fin 4, B ∈ (Tile.Construction.Family.OriginE.probeRace j).stock ∨ B ∈
        (Tile.Construction.Family.OriginE.retCd j).stock ∨
      B = Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 ∨ B =
          Tile.Construction.Family.OriginE.gateTile j := by sorry

end Ns

end Origin

end Construction

end Tile
