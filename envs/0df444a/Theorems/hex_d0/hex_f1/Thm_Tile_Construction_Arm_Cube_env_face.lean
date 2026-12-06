-- Prove2me | Theorems.hex_d0.hex_f1.Thm_Tile_Construction_Arm_Cube_env_face
-- name    : Tile.Construction.Arm.Cube.env_face
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:14:56.161248+00:00
-- url     : https://prove2.me/theorems/d0f173dd-1f8e-57a0-b4c2-5822b467d8a4
-- title:
--   Lemma env_face (Arm.Cube)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.Cube.env_face` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.Cube`). Source docstring: **A standard pass cell of the chain of bay `bay`** is in the cube of its block `B` or in the cube of the block across the chain's exit side. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Cube.lean#L42

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem env_face (n : ℕ) (B : Position 2) (s : ℕ) (bay : Fin 3)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ chainOf n bay) (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n)
        (hk : l.kind = .std)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed B ∨
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
        Tile.Construction.Encoding.GridLayout.slice.embed
          (destination (B, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) := by sorry

end Cube

end Arm

end Construction

end Tile
