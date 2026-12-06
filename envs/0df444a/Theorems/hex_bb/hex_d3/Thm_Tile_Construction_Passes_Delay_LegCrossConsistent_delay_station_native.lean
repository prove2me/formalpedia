-- Prove2me | Theorems.hex_bb.hex_d3.Thm_Tile_Construction_Passes_Delay_LegCrossConsistent_delay_station_native
-- name    : Tile.Construction.Passes.Delay.LegCrossConsistent.delay_station_native
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:24:00.214533+00:00
-- url     : https://prove2.me/theorems/bbd351c5-ac80-5d11-ae65-ae59c8cc5dbb
-- title:
--   Lemma delay_station_native (Passes.Delay.LegCrossConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.LegCrossConsistent.delay_station_native` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.LegCrossConsistent`). Source docstring: Every original DELAY station position belongs to its actual native read/write shape. This is a position projection, never tile identification. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/LegCrossConsistent.lean#L29

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LegCrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control (Mode Parity DState DKey delta)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh segC headPiece)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun StringMove)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

theorem delay_station_native (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Delay.Station.stationPiece mu p s b).map Prod.fst) :
    Tile.Construction.Passes.Lift.Lift1J.P3 q ∈ (Tile.Construction.Travel.J.entsT p b
        (delta s b).1).map Tile.Construction.Passes.Lift.Lift1J.Ent.c := by sorry

end LegCrossConsistent

end Delay

end Passes

end Construction

end Tile
