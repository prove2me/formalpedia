-- Prove2me | Theorems.hex_74.hex_32.Thm_Tile_Construction_Prefix_ReaderChainVacancy_delivered_misses_initialVacNeed
-- name    : Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:55:43.724643+00:00
-- url     : https://prove2.me/theorems/74328eb4-c2ba-5803-8886-190b15a6a488
-- title:
--   Lemma delivered_misses_initialVacNeed (Prefix.ReaderChainVacancy)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ReaderChainVacancy`). Source docstring: **Gate 3.** For every delivered word, the actual Q6SER schedule in the chain frame writes no cell of `initialVacNeed`: neither the CHAIN route and exit, nor any PROBE row or reset vacancy of the finite future reserve. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainVacancy.lean#L158

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_9c.hex_1f.Def_Tile_Construction_Prefix_ReaderProbeLedgerSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (q6serDriver)

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity)

open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)

open Tile.Construction.Probe.Word (probeWord rowWord val)

open Tile.Construction.Probe.RowReset (posCell pgCells)

open Tile.Construction.Probe.LedgerChainSeparation (frameCell)

open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)

open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

open Tile.Construction.Prefix.ReaderChainMaterial

section Vacancy

variable (S : System 3 Label) (C M : ℕ) (d0 d1 mark : Bool) (c : List (Bool × Bool))
  (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)

theorem delivered_misses_initialVacNeed (hfs : fs.length = 14)
    (hC : (deliveredWord d0 d1 mark c fs body ds).length = C + 2)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    Disjoint (qCells S C (deliveredWord d0 d1 mark c fs body ds))
      (initialVacNeed S C M ds) := by sorry

end Vacancy

end ReaderChainVacancy

end Prefix

end Construction

end Tile
