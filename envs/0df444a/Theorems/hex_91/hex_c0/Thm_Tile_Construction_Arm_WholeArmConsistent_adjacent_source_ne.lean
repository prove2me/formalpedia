-- Prove2me | Theorems.hex_91.hex_c0.Thm_Tile_Construction_Arm_WholeArmConsistent_adjacent_source_ne
-- name    : Tile.Construction.Arm.WholeArmConsistent.adjacent_source_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:38:50.17492+00:00
-- url     : https://prove2.me/theorems/91c04766-7e2c-5652-85f4-9b843baff3f7
-- title:
--   Lemma adjacent_source_ne (Arm.WholeArmConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.WholeArmConsistent.adjacent_source_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.WholeArmConsistent`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/WholeArmConsistent.lean#L581

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

theorem adjacent_source_ne
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s idx i ctx f)
    (hB : At code.tiles.length root bay s (idx+1) j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by sorry

end

end WholeArmConsistent

end Arm

end Construction

end Tile
