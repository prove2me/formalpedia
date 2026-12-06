-- Prove2me | Theorems.hex_5c.hex_e1.Thm_Tile_Construction_Passes_Delay_StationRegistration_removed_no_station
-- name    : Tile.Construction.Passes.Delay.StationRegistration.removed_no_station
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:44:32.783847+00:00
-- url     : https://prove2.me/theorems/5ce13ffc-e3ba-4814-bdd4-6908c7695d11
-- title:
--   Lemma removed_no_station (Passes.Delay.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.StationRegistration.removed_no_station` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.StationRegistration`). Source docstring: No removed old deposit-prefix type has an occupied retained-route query face. This uses original serial source constructors, not a test of all removed physical tiles. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StationRegistration.lean#L1235

import Definitions.hex_02.hex_ee.Def_Tile_Construction_Passes_Delay_StationRegistration
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem removed_no_station (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.E) (g : Label) (hg : StationWire g)
    (r : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) := by sorry

end

end StationRegistration

end Delay

end Passes

end Construction

end Tile
