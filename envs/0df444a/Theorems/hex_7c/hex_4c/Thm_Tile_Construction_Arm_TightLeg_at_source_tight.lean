-- Prove2me | Theorems.hex_7c.hex_4c.Thm_Tile_Construction_Arm_TightLeg_at_source_tight
-- name    : Tile.Construction.Arm.TightLeg.at_source_tight
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:46:35.725803+00:00
-- url     : https://prove2.me/theorems/7c4c88b4-993d-4c4d-aa11-09104f90ba15
-- title:
--   Lemma at_source_tight (Arm.TightLeg)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.TightLeg.at_source_tight` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.TightLeg`). Source docstring: **Tight local box of an actual outgoing leg.** Every source cell of pass `i` of leg `idx` lies, in the leg frame, in the tight box of its segment kind. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/TightLeg.lean#L115

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.TightLeg

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Arm.TightBox

section Delay

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Delay

theorem at_source_tight {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧
      TightSeg (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) (segAt bay idx) (ptOf a.1) := by sorry

end TightLeg

end Arm

end Construction

end Tile
