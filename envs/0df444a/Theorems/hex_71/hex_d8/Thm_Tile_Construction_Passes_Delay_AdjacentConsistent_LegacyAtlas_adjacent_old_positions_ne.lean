-- Prove2me | Theorems.hex_71.hex_d8.Thm_Tile_Construction_Passes_Delay_AdjacentConsistent_LegacyAtlas_adjacent_old_positions_ne
-- name    : Tile.Construction.Passes.Delay.AdjacentConsistent.LegacyAtlas.adjacent_old_positions_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:38:45.001673+00:00
-- url     : https://prove2.me/theorems/71d8ef50-9462-5673-b69e-75d6ffff5a40
-- title:
--   Lemma adjacent_old_positions_ne (Passes.Delay.AdjacentConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.AdjacentConsistent.LegacyAtlas.adjacent_old_positions_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.AdjacentConsistent`). Source docstring: Retained old components of two actual consecutive DELAY passes are position-disjoint. The original edge, At and exact emitted memberships supply all atlas hypotheses. Repaired deposit prefixes are intentionally excluded. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/AdjacentConsistent.lean#L953

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_f4.hex_3b.Def_Tile_Construction_Passes_Delay_AdjacentConsistent
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide (Pt)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

theorem adjacent_old_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run run' : DelayRun) (f f' : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hn : passNext ⟨run.word,.delay run⟩ f = some (.outgoing ⟨run'.word,.delay run'⟩ f'))
    (P Q : SourcePiece) (hP : P ∈ delayPieces run) (hQ : Q ∈ delayPieces run')
    (hoP : OldConstructor P) (hoQ : OldConstructor Q)
    (m t : SMove) (hm : m ∈ P.moves f.turn) (ht : t ∈ Q.moves f'.turn) :
    f.place m.1 ≠ f'.place t.1 := by sorry

end LegacyAtlas

end AdjacentConsistent

end Delay

end Passes

end Construction

end Tile
