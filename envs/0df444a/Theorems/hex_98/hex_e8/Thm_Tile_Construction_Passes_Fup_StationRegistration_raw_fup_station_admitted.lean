-- Prove2me | Theorems.hex_98.hex_e8.Thm_Tile_Construction_Passes_Fup_StationRegistration_raw_fup_station_admitted
-- name    : Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:49.731102+00:00
-- url     : https://prove2.me/theorems/98e8dbe6-a346-5f5f-8f7f-e59f3a9156c4
-- title:
--   Lemma raw_fup_station_admitted (Passes.Fup.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fup.StationRegistration`). Source docstring: The original station-parent SourceRegistration branch: all passes, both actual parities, every column, every local ordinal, with the original prior, raw parent, whole-node binding and selected root. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/StationRegistration.lean#L780

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StationRegistration.Route

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2}

end

end Tile.Construction.Passes.Fup.StationRegistration.Route

namespace Tile.Construction.Passes.Fup.StationRegistration.Material

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

end

end Tile.Construction.Passes.Fup.StationRegistration.Material

namespace Tile.Construction.Passes.Fup.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.StationRegistration.Route

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}
  {raw : RawSkeleton history} {N : Nat}

theorem raw_fup_station_admitted (raw : RawSkeleton history) {N : Nat}
    (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (source : r.source = .fupStation root pass column) :
    Admitted raw c (prevOf T c hc) := by sorry

end

end StationRegistration

end Fup

end Passes

end Construction

end Tile
