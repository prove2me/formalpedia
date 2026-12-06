-- Prove2me | Theorems.hex_6f.hex_0a.Thm_Tile_Construction_Passes_Delay_TailRegistration_dly_route_preimage
-- name    : Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:10:23.184519+00:00
-- url     : https://prove2.me/theorems/6f0ab884-b0c3-595e-9336-c145713f6f65
-- title:
--   Lemma dly_route_preimage (Passes.Delay.TailRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.TailRegistration.dly_route_preimage` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.TailRegistration`). Source docstring: The original keyed route/west spelling determines its complete typed label and physical frame. The gate's intrinsic frame is retained in the comparison and excluded by its actual north namespace. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TailRegistration.lean#L616

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem dly_route_preimage (a g : Label) (hg : RouteQuery g) (j r : Fin 4)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j =
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r) : a=g ∧ j=r := by sorry

end

end TailRegistration

end Delay

end Passes

end Construction

end Tile
