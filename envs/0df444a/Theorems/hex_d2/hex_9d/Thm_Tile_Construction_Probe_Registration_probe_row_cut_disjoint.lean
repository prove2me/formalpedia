-- Prove2me | Theorems.hex_d2.hex_9d.Thm_Tile_Construction_Probe_Registration_probe_row_cut_disjoint
-- name    : Tile.Construction.Probe.Registration.probe_row_cut_disjoint
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:47:59.275633+00:00
-- url     : https://prove2.me/theorems/d29dabad-4289-5839-8112-1b7b2deab63f
-- title:
--   Lemma probe_row_cut_disjoint (Probe.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.Registration.probe_row_cut_disjoint` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.Registration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Registration.lean#L339

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Label Parity rawTile readerPos readerPiece labelSpell)

open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile)

open Tile.Construction.Probe.StationChain (TMove FLink)

open Tile.Construction.Probe.StationFaces (inF)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Probe.TailRouteProbeDecoder (D)

open Tile.Construction.Intake.Parents (probeLast resetFirst context_probe_eq context_probe_head)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem probe_row_cut_disjoint (c : ReceiverContext code)
    (row : Fin (c.height + 1))
    (i : Fin (c.probeMoves hcode hseed row).length)
    (q : Position 3)
    (hq : q ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M
      c.fields.ds row.val).cutOccupied .head true
        (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds row.val)) :
    ((c.probeMoves hcode hseed row).get i).1 ≠ c.place q := by sorry

end

end Registration

end Probe

end Construction

end Tile
