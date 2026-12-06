-- Prove2me | Theorems.hex_70.hex_a1.Thm_Tile_Construction_Intake_ProspectiveWordCoupling_prospective_chosen_decoded
-- name    : Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:55:40.497813+00:00
-- url     : https://prove2.me/theorems/70a16a1e-ac63-550b-9535-909378b86e0e
-- title:
--   Lemma prospective_chosen_decoded (Intake.ProspectiveWordCoupling)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.ProspectiveWordCoupling`). Source docstring: The selected record is decoded in the same final state, as a consequence of the actual TAKE. No decoded-value premise is added to SourceSelection. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ProspectiveWordCoupling.lean#L50

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem prospective_chosen_decoded (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∃ hp : 1 ≤ sel.root.chosen.val+1 ∧ sel.root.chosen.val+1≤code.tiles.length,
      alpha.1 x=some (Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val+1) hp) := by sorry

end

end ProspectiveWordCoupling

end Intake

end Construction

end Tile
