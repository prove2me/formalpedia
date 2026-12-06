-- Prove2me | Theorems.hex_65.hex_cd.Thm_Tile_Construction_Probe_Registration_raw_probe_admitted
-- name    : Tile.Construction.Probe.Registration.raw_probe_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:07:09.887701+00:00
-- url     : https://prove2.me/theorems/65cd2d88-a1f7-579c-94cf-0725fad26c6b
-- title:
--   Lemma raw_probe_admitted (Probe.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.Registration.raw_probe_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.Registration`). Source docstring: Exactly the original current-occurrence SourceRegistration conclusion. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Registration.lean#L1309

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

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

open Tile.Construction.Prefix.ProbeStore (tile2)

open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (startL runL termL retA retB loL)

open Tile.Construction.Prefix.ProbeGuide (guidePiece)

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem raw_probe_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (source : (prevOf T child atRank parent earlier).source =
      .receiver context (.probe row index)) :
    ∃ reg : AuthRegistration history child,
      EdgeData (raw := raw) (prevOf T child atRank) reg ∧
      ∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
          reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T child atRank) d.source.root := by sorry

end

end Registration

end Probe

end Construction

end Tile
