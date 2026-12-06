-- Prove2me | Theorems.hex_d0.hex_70.Thm_Tile_Construction_Intake_DesiredTakeContinuation_retCd_ne_intake
-- name    : Tile.Construction.Intake.DesiredTakeContinuation.retCd_ne_intake
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:59.230781+00:00
-- url     : https://prove2.me/theorems/d0704863-8690-56b1-96ae-ea351139e7c6
-- title:
--   Lemma retCd_ne_intake (Intake.DesiredTakeContinuation)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DesiredTakeContinuation.retCd_ne_intake` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DesiredTakeContinuation`). Source docstring: Static own-intake clearance, without an occurrence or current assembly. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DesiredTakeContinuation.lean#L125

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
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

theorem retCd_ne_intake (c : ReceiverContext code) (r r' : ReceiverRole hcode hseed c)
    (hr : IsRetCd r) (hr' : IsIntake r') : r.move.1 ≠ r'.move.1 := by sorry

end

end DesiredTakeContinuation

end Intake

end Construction

end Tile
