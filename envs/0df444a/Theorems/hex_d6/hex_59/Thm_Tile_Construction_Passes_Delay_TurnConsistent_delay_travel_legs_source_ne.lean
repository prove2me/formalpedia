-- Prove2me | Theorems.hex_d6.hex_59.Thm_Tile_Construction_Passes_Delay_TurnConsistent_delay_travel_legs_source_ne
-- name    : Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:15:00.712991+00:00
-- url     : https://prove2.me/theorems/d65930ba-ad7d-5f80-8eec-1ff1cf7b7be7
-- title:
--   Lemma delay_travel_legs_source_ne (Passes.Delay.TurnConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.TurnConsistent`). Source docstring: All four original DELAY-to-turned-TRAVEL interfaces, with every older deposit generation retained. Original rooted At and actual source membership produce the turn, next-pass-zero and shared read-bit facts. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TurnConsistent.lean#L965

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TurnConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece StringMove NativeFrame RunKind)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

theorem delay_travel_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by sorry

end TurnConsistent

end Delay

end Passes

end Construction

end Tile
