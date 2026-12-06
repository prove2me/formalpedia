-- Prove2me | Theorems.hex_da.hex_76.Thm_Tile_Construction_Arm_Consistent_pass_at_positions_nodup
-- name    : Tile.Construction.Arm.Consistent.pass_at_positions_nodup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:38:59.742469+00:00
-- url     : https://prove2.me/theorems/da763e4e-bc77-5e05-9775-c3dfc48e64ac
-- title:
--   Lemma pass_at_positions_nodup (Arm.Consistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.Consistent.pass_at_positions_nodup` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.Consistent`). Source docstring: Every one of the seven actual pass families has unique placed sites. No live key is added: liftPieces retains its own existing choice or is empty. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Consistent.lean#L194

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

theorem pass_at_positions_nodup {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ctx : RunContext) (f : NativeFrame) (hA : At n root bay s idx i ctx f) :
    (((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by sorry

end Consistent

end Arm

end Construction

end Tile
