-- Prove2me | Theorems.hex_d0.hex_b2.Thm_Tile_Construction_Progress_CaseEntrySfClosed_prefixAgreement_sf
-- name    : Tile.Construction.Progress.CaseEntrySfClosed.prefixAgreement_sf
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:22:08.321213+00:00
-- url     : https://prove2.me/theorems/d0b2e0b6-eb6f-5f4c-b2e4-7e841cba8f87
-- title:
--   Lemma prefixAgreement_sf (Progress.CaseEntrySfClosed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Progress.CaseEntrySfClosed.prefixAgreement_sf` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Progress.CaseEntrySfClosed`). Source docstring: Actual SELECT material in an undecoded receiver agrees with its prescribed final-binder list. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseEntrySfClosed.lean#L341

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySfClosed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseEntrySf

open Tile.Construction.Select.PrefixEffect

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

theorem prefixAgreement_sf : PrefixAgreement code hcode hseed
    (S_f (hcode := hcode) (hseed := hseed)) := by sorry

end

end CaseEntrySfClosed

end Progress

end Construction

end Tile
