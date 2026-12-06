-- Prove2me | Theorems.hex_a2.hex_c8.Thm_Tile_Construction_Family_GateClosed_owning_cbp_fibre
-- name    : Tile.Construction.Family.GateClosed.owning_cbp_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:30.559602+00:00
-- url     : https://prove2.me/theorems/a2c8fedf-ae07-5df0-8d2c-ed6a032dc145
-- title:
--   Lemma owning_cbp_fibre (Family.GateClosed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.GateClosed.owning_cbp_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.GateClosed`). Source docstring: The owning CBP fibre is exactly the singleton, with no extra source-table, stock-wide, or physical-model assumption. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/GateClosed.lean#L245

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.GateClosed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem owning_cbp_fibre (s : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = {gateHeader s} := by sorry

end GateClosed

end Family

end Construction

end Tile
