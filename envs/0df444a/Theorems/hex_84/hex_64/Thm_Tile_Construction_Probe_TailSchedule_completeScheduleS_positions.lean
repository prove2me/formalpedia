-- Prove2me | Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
-- name    : Tile.Construction.Probe.TailSchedule.completeScheduleS_positions
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:45:33.770656+00:00
-- url     : https://prove2.me/theorems/8464fd6c-0d2d-5a40-b43e-2e346eacd119
-- title:
--   Lemma completeScheduleS_positions (Probe.TailSchedule)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.TailSchedule.completeScheduleS_positions` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.TailSchedule`). Source docstring: **The structural P5 chronology has the cells of the numeric one, in order.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSchedule.lean#L103

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
import Definitions.hex_2a.hex_b3.Def_Tile_Construction_Probe_TailSchedule
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

theorem completeScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    (completeScheduleS S s n m ds).map (·.position) =
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule SN n m ds).map
          (·.position) := by sorry

end

end TailSchedule

end Probe

end Construction

end Tile
