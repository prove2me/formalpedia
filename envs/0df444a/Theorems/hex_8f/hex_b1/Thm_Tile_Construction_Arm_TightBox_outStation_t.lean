-- Prove2me | Theorems.hex_8f.hex_b1.Thm_Tile_Construction_Arm_TightBox_outStation_t
-- name    : Tile.Construction.Arm.TightBox.outStation_t
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:26.669707+00:00
-- url     : https://prove2.me/theorems/8fb1b68d-e8e4-58b1-8540-684a02352c08
-- title:
--   Lemma outStation_t (Arm.TightBox)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.TightBox.outStation_t` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.TightBox`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/TightBox.lean#L89

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_6c.hex_9b.Def_Tile_Construction_Transport_PieceBoxRoutes
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.TightBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece RunContext NativeFrame DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Delay.Cube (InBox)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

noncomputable section

section Pieces

open Tile.Construction.Passes.Out.BtermLiftJ (P cellsM headCell bodyM routeM)

theorem outStation_t (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4)
    (odd : Bool)
    (c : Fin word.bits.length) (trace : Tile.Construction.Passes.Out.OutgoingSource.OutColumn side
        odd word.bits c)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.outStation word side odd c trace).moves j) :
    InBox (-3) (32 * (word.bits.length : ℤ)) (-1) 25 (-1) 11 (ptOf m.1) := by sorry

end Pieces

end

end TightBox

end Arm

end Construction

end Tile
