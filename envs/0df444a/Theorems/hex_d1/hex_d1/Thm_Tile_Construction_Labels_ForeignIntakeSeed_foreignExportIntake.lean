-- Prove2me | Theorems.hex_d1.hex_d1.Thm_Tile_Construction_Labels_ForeignIntakeSeed_foreignExportIntake
-- name    : Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:31:21.630817+00:00
-- url     : https://prove2.me/theorems/d1d1cd8a-1c55-5110-865e-abc3ccf7e163
-- title:
--   Lemma foreignExportIntake (Labels.ForeignIntakeSeed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Labels.ForeignIntakeSeed`). Source docstring: ForeignExportIntake for the complete original intake script. Every possible actual foreign coincidence has now been excluded. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ForeignIntakeSeed.lean#L96

import Definitions.hex_66.hex_ef.Def_Tile_Construction_Progress_CaseHeadNoClaim
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeSeed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem foreignExportIntake : ForeignExportIntake code hcode hseed := by sorry

end

end ForeignIntakeSeed

end Labels

end Construction

end Tile
