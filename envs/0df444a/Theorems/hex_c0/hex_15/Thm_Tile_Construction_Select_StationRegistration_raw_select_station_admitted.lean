-- Prove2me | Theorems.hex_c0.hex_15.Thm_Tile_Construction_Select_StationRegistration_raw_select_station_admitted
-- name    : Tile.Construction.Select.StationRegistration.raw_select_station_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:58.626312+00:00
-- url     : https://prove2.me/theorems/c015757e-faa0-5fd7-af19-17fc51eeb6ac
-- title:
--   Lemma raw_select_station_admitted (Select.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.StationRegistration.raw_select_station_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.StationRegistration`). Source docstring: Every actual raw birth whose registered parent is an original SELECT station is admitted, over all columns, ordinals and original choice rows. Encoding, parity, activity, guard occupancy and live reset data are all produced internally from the given strict-past Tower and positive contact. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StationRegistration.lean#L1035

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.WordTrace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain

section Tower

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select.Data (occList readGuard exitGuard)

open Tile.Construction.Labels.SelExhaustion (tab srcSys σk)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Head.EvenCbpRegistration (even_data station)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem raw_select_station_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c=n)
    (p : history.NonseedOccurrence) (hp : history.rank p<history.rank c)
    (hpar : (raw.parent c).atom.ref=.birth (history.rank p))
    (r : SelectStationRole) (ch : Option EntryRef)
    (registered : (prevOf T c hc p hp).source=.selectStation r ch) :
    Admitted raw c (prevOf T c hc) := by sorry

end

end StationRegistration

end Select

end Construction

end Tile
