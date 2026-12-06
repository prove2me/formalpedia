-- Prove2me | Theorems.hex_b5.hex_2a.Thm_Tile_Construction_Passes_Lift_WholeSchedule_round_positions_nodup
-- name    : Tile.Construction.Passes.Lift.WholeSchedule.round_positions_nodup
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:25.765529+00:00
-- url     : https://prove2.me/theorems/b52a4388-bd0d-5e9e-9b0a-37cb6764bdc6
-- title:
--   Lemma round_positions_nodup (Passes.Lift.WholeSchedule)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.WholeSchedule.round_positions_nodup` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.WholeSchedule`). Source docstring: A complete row, PROBE pass + actual translated reset, is position-Nodup for every payload word; only source table and coordinate certificates. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/WholeSchedule.lean#L207

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.WholeSchedule

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Chain.ProbeCut (chainEffect)

open Tile.Construction.Prefix.Q6serGen (pInitial)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

theorem round_positions_nodup (S : System 3 Label)
    (hphysics : S.glue = Tile.Checker.TreeStock.physics labelCount)
    (C M : ℕ) (ds : List Bool) (i : ℕ) :
    ((roundSchedule S C M ds i).map (fun p => p.position)).Nodup := by sorry

end WholeSchedule

end Lift

end Passes

end Construction

end Tile
