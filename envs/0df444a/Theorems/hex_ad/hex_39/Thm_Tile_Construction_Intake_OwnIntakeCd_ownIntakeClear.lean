-- Prove2me | Theorems.hex_ad.hex_39.Thm_Tile_Construction_Intake_OwnIntakeCd_ownIntakeClear
-- name    : Tile.Construction.Intake.OwnIntakeCd.ownIntakeClear
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:15:06.887277+00:00
-- url     : https://prove2.me/theorems/ad391e1f-42b0-56bd-ab9b-d65948210208
-- title:
--   Lemma ownIntakeClear (Intake.OwnIntakeCd)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnIntakeCd.ownIntakeClear` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnIntakeCd`). Source docstring: **`OwnIntakeClear`**: the own intake roles and the claim of `c` miss every RET/CD site and the LU site. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnIntakeCd.lean#L634

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeCd

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section CD

open Tile.Construction.Return.CdNativeJ

end CD

section Chain

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.ScheduleIdx

end Chain

section Sched

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

end Sched

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Roles

theorem ownIntakeClear : OwnIntakeClear code hcode hseed := by sorry

end

end OwnIntakeCd

end Intake

end Construction

end Tile
