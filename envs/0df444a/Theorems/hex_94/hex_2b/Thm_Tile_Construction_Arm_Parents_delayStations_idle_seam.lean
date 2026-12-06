-- Prove2me | Theorems.hex_94.hex_2b.Thm_Tile_Construction_Arm_Parents_delayStations_idle_seam
-- name    : Tile.Construction.Arm.Parents.delayStations_idle_seam
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:23:29.552279+00:00
-- url     : https://prove2.me/theorems/942b6325-90ab-53b4-8ac5-272501a4e3de
-- title:
--   Lemma delayStations_idle_seam (Arm.Parents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.Parents.delayStations_idle_seam` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.Parents`). Source docstring: The actual last station hands its own final idle key to the original return's first tile. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Parents.lean#L1590

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

theorem delayStations_idle_seam (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (phase : Nat) (hk : run.key=.idle phase) (f : NativeFrame)
    (hL : 0 < run.word.bits.length) :
    Tile.Construction.Passes.Fup.Links.Seam ((List.finRange run.word.bits.length).flatMap fun c =>
      placed f ((SourcePiece.delayStation run c).moves f.turn))
      (placed f ((SourcePiece.delayIdle run phase hk).moves f.turn)) := by sorry

end

end Parents

end Arm

end Construction

end Tile
