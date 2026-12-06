-- Prove2me | Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS
-- name    : Tile.Construction.Travel.AdjacentConsistent.travel_RS
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:29:07.195178+00:00
-- url     : https://prove2.me/theorems/79057900-d527-4c4b-b146-5e833dfbbdf4
-- title:
--   Lemma travel_RS (Travel.AdjacentConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.AdjacentConsistent.travel_RS` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.AdjacentConsistent`). Source docstring: OLD emitted route / NEXT unsheared station. Every width L≥2 and every actual next station column c<L; station parity/read/written parameters are deliberately arbitrary, because no coupling is needed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/AdjacentConsistent.lean#L368

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

theorem travel_RS (L : Nat) (hL : 2 ≤ L)
    (p : Parity) (b v : Bool) (c : Nat) (hc : c < L)
    (e : Ent) (he : e ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L - 1)) :
    q ≠ up17 (sx (32 * (c : ℤ)) e.c) := by sorry

end AdjacentConsistent

end Travel

end Construction

end Tile
