-- Prove2me | Theorems.hex_d6.hex_b1.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_F_query_fibre
-- name    : Tile.Construction.Passes.Delay.DepositOldBoundary.F_query_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:30:50.877819+00:00
-- url     : https://prove2.me/theorems/d6b1a6e6-1e52-5bbf-af8d-1995a6083b9f
-- title:
--   Lemma F_query_fibre (Passes.Delay.DepositOldBoundary)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.DepositOldBoundary.F_query_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.DepositOldBoundary`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositOldBoundary.lean#L78

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem F_query_fibre (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) =
      (dlyComponent j).fibre e (some (framedQuery q r)) := by sorry

end DepositOldBoundary

end Delay

end Passes

end Construction

end Tile
