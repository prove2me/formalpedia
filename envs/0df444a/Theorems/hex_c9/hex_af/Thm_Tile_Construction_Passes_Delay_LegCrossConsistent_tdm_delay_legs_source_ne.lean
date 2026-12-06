-- Prove2me | Theorems.hex_c9.hex_af.Thm_Tile_Construction_Passes_Delay_LegCrossConsistent_tdm_delay_legs_source_ne
-- name    : Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:24:07.674403+00:00
-- url     : https://prove2.me/theorems/c9af5f66-a950-5052-be00-d34f4745d0a5
-- title:
--   Lemma tdm_delay_legs_source_ne (Passes.Delay.LegCrossConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.LegCrossConsistent`). Source docstring: The original TDM2-to-DELAY leg interface. Both words, parity, final and initial pass indices and the real negative-z frame shift are derived from the same rooted At clauses, without a new handoff or bit premise. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/LegCrossConsistent.lean#L928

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

open Tile.Construction.Passes.Delay.StructuralRouteContinuation (continuingPiece segmentPiece nextLaunch)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine NativeFrame RunContext RunKind)

open Tile.Construction.Passes.Lift.Lift1J (Ent Pt)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Travel.RouteOK (modeAt)

theorem tdm_delay_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (ht : segAt bay idx=.tdm stage) (hd : segAt bay (idx+1)=.dly stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by sorry

end LegCrossConsistent

end Delay

end Passes

end Construction

end Tile
