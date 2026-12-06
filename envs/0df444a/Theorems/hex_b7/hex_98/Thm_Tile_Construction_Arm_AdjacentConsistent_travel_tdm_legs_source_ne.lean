-- Prove2me | Theorems.hex_b7.hex_98.Thm_Tile_Construction_Arm_AdjacentConsistent_travel_tdm_legs_source_ne
-- name    : Tile.Construction.Arm.AdjacentConsistent.travel_tdm_legs_source_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:05:52.909852+00:00
-- url     : https://prove2.me/theorems/b79805ed-aa11-4546-a8a8-d4fb70d56ccf
-- title:
--   Lemma travel_tdm_legs_source_ne (Arm.AdjacentConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.AdjacentConsistent.travel_tdm_legs_source_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.AdjacentConsistent`). Source docstring: The original bay-2 TRAVEL stage-1 to TDM stage-2 interface. The actual rooted clauses produce mode, pass, word and parity without a new premise. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/AdjacentConsistent.lean#L367

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece StringMove WordVersion RunContext RunKind NativeFrame Engine)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len)

open Tile.Construction.Travel.Word (stageVal stageWord chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

theorem travel_tdm_legs_source_ne
    {n : Nat} {root : Root} {s i j : Nat} {P Q : SourcePiece}
    {f g : NativeFrame} {a b : StringMove}
    (hA : At n root 2 s 4 i P.context f)
    (hB : At n root 2 s 5 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by sorry

end AdjacentConsistent

end Arm

end Construction

end Tile
