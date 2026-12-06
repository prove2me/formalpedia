-- Prove2me | Theorems.hex_4b.hex_d9.Thm_Tile_Construction_Intake_DesiredTakeContinuation_receiver_consistent
-- name    : Tile.Construction.Intake.DesiredTakeContinuation.receiver_consistent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:35:28.644266+00:00
-- url     : https://prove2.me/theorems/4bd9358e-73a5-58b9-adb8-7522a58d4bdd
-- title:
--   Lemma receiver_consistent (Intake.DesiredTakeContinuation)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DesiredTakeContinuation.receiver_consistent` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DesiredTakeContinuation`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DesiredTakeContinuation.lean#L175

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DesiredTakeContinuation

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.Chain Tile.Construction.Progress.ColoredOneStep

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Progress.CaseClaimNoEntry

theorem receiver_consistent (c : ReceiverContext code) :
    SiteConsistent ((receiverRoles (hcode := hcode) (hseed := hseed) c).map ReceiverRole.move) := by sorry

end

end DesiredTakeContinuation

end Intake

end Construction

end Tile
