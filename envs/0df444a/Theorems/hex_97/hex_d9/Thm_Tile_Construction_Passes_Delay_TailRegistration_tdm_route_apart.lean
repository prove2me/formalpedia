-- Prove2me | Theorems.hex_97.hex_d9.Thm_Tile_Construction_Passes_Delay_TailRegistration_tdm_route_apart
-- name    : Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:04:14.702845+00:00
-- url     : https://prove2.me/theorems/97d95247-01bd-5e77-8531-22fc74271a05
-- title:
--   Lemma tdm_route_apart (Passes.Delay.TailRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.TailRegistration.tdm_route_apart` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.TailRegistration`). Source docstring: The actual sheared TDM route generator has no retained DELAY route or west label on any face, after independent physical rotations. This covers its real reset and final launch overrides as well as every private shear. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/TailRegistration.lean#L412

import Definitions.hex_a2.hex_85.Def_Tile_Construction_Passes_Delay_TailRegistration
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TailRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem tdm_route_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∀ e l, t e=some l → ∀ g, RouteQuery g → ∀ j k : Fin 4,
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
          Tile.Construction.Labels.SourceSpell.frame l k := by sorry

end

end TailRegistration

end Delay

end Passes

end Construction

end Tile
