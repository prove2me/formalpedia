-- Prove2me | Theorems.hex_6d.hex_cc.Thm_Tile_Construction_Arm_OwnReceiverApart_arm_ne_role
-- name    : Tile.Construction.Arm.OwnReceiverApart.arm_ne_role
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:38:55.275339+00:00
-- url     : https://prove2.me/theorems/6dccd2ee-d057-5643-8e5a-e34c753ba948
-- title:
--   Lemma arm_ne_role (Arm.OwnReceiverApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.OwnReceiverApart.arm_ne_role` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.OwnReceiverApart`). Source docstring: **No arm move of a root of sender `x` sits on a receiver role of a context with receiver `x`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/OwnReceiverApart.lean#L185

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_c7.hex_85.Def_Tile_Construction_Intake_DeliveryOwnReceiverApart
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.OwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide opp rotSide gX gY)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

open Tile.Construction.Intake.DeliveryOwnReceiverApart (RoleLane)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem arm_ne_role {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed
    ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    (c : ReceiverContext code) (hrec : c.receiver = ρ.word.sender)
    (r : ReceiverRole hcode hseed c) :
    ∀ m ∈ Tile.Construction.Arm.Passes.armMoves ρ bay fork, m.1 ≠ r.move.1 := by sorry

end

end OwnReceiverApart

end Arm

end Construction

end Tile
