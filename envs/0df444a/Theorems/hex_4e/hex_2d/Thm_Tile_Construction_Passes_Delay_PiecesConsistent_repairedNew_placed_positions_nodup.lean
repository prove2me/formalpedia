-- Prove2me | Theorems.hex_4e.hex_2d.Thm_Tile_Construction_Passes_Delay_PiecesConsistent_repairedNew_placed_positions_nodup
-- name    : Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:24:13.217687+00:00
-- url     : https://prove2.me/theorems/4e2d0d4c-afe9-5ab7-9bd3-3551e705c7f9
-- title:
--   Lemma repairedNew_placed_positions_nodup (Passes.Delay.PiecesConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.PiecesConsistent`). Source docstring: Native placement changes no source multiplicity and no tile value. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/PiecesConsistent.lean#L60

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PiecesConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.DepositRepairStock

noncomputable section

theorem repairedNew_placed_positions_nodup (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run h).moves f.turn)).map Prod.fst).Nodup := by sorry

end

end PiecesConsistent

end Delay

end Passes

end Construction

end Tile
