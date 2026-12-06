-- Prove2me | Theorems.hex_68.hex_52.Thm_Tile_Construction_Passes_Tdm_ShearedSameLegConsistent_tdn_adjacent_at_positions_ne
-- name    : Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:39:59.270154+00:00
-- url     : https://prove2.me/theorems/685246b4-03ea-4a25-acd5-609233b2f888
-- title:
--   Lemma tdn_adjacent_at_positions_ne (Passes.Tdm.ShearedSameLegConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.ShearedSameLegConsistent`). Source docstring: Every original adjacent TDN source pass, including the bay-dependent source offset. No independent read bit or source-pass premise is needed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ShearedSameLegConsistent.lean#L751

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearedSameLegConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent Parity)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (trvCells up17)

open Tile.Construction.Passes.Tdm.ShearBoundaryConsistent (un7)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion SourcePiece Engine StringMove NativeFrame RunContext bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr phi cK mk0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt)

attribute [local irreducible] Tile.Construction.Travel.J.entsT
    Tile.Construction.Passes.Tdn.StructJ.entsN

theorem tdn_adjacent_at_positions_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx=.tdn)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s idx (i+1) Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by sorry

end ShearedSameLegConsistent

end Tdm

end Passes

end Construction

end Tile
