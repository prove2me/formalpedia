-- Prove2me | Theorems.hex_d1.hex_74.Thm_Tile_Construction_Progress_CaseEntrySf_losingIntakeSelectClear_sf
-- name    : Tile.Construction.Progress.CaseEntrySf.losingIntakeSelectClear_sf
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:57:38.05561+00:00
-- url     : https://prove2.me/theorems/d1746e52-fdec-5339-ae5b-90dd086c5df3
-- title:
--   Lemma losingIntakeSelectClear_sf (Progress.CaseEntrySf)
-- statement:
--   Auxiliary lemma `Tile.Construction.Progress.CaseEntrySf.losingIntakeSelectClear_sf` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Progress.CaseEntrySf`). Source docstring: The prescribed SELECT script misses losing sides' nonclaim intake material. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseEntrySf.lean#L228

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem losingIntakeSelectClear_sf : LosingIntakeSelectClear code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) := by sorry

end

end CaseEntrySf

end Progress

end Construction

end Tile
