-- Prove2me | Theorems.hex_97.hex_3f.Thm_Tile_Construction_Prefix_GuideFork_station_postReader_routeOK
-- name    : Tile.Construction.Prefix.GuideFork.station_postReader_routeOK
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:32:52.662146+00:00
-- url     : https://prove2.me/theorems/973f59ba-c771-4822-ba40-383fb5d3047a
-- title:
--   Lemma station_postReader_routeOK (Prefix.GuideFork)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.GuideFork.station_postReader_routeOK` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.GuideFork`). Source docstring: Source route from the reader's last cell through store, optional double, return, patched LO, the actual detour choice, guide, and fork. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/GuideFork.lean#L1230

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.GuideInterior

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PostLoRoute

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.ReturnPath

open Tile.Construction.Prefix.ResetReceivers

open Tile.Construction.Prefix.OddContinuation

open Tile.Construction.Prefix.ReaderSchedule Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.ReturnOrder

theorem station_postReader_routeOK (S : System 3 Label)
    (hstock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool)
    (hstrength : ∀ l, 0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (nativeThroughLo s b ++ stationContinuation s b) := by sorry

end GuideFork

end Prefix

end Construction

end Tile
