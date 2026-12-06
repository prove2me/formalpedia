-- Prove2me | Theorems.hex_cd.hex_97.Thm_Tile_Construction_Intake_SourceSelection_sourceSelection
-- name    : Tile.Construction.Intake.SourceSelection.sourceSelection
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:03.318112+00:00
-- url     : https://prove2.me/theorems/cd9767e2-1ace-5e55-8dcf-cd869a01744f
-- title:
--   Lemma sourceSelection (Intake.SourceSelection)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.SourceSelection.sourceSelection` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.SourceSelection`). Source docstring: **Steps A–D.** Every decoded nonseed block of an Adm₀ certificate has a source selection; otherwise it decodes by the native seed centre. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/SourceSelection.lean#L110

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.SourceSelection

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root)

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem sourceSelection {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2}
    {u : TileType 2 (GluePort code.Label)} (hx : alpha.1 x = some u) :
    (∃ centerTile,
        (simulator code hcode hseed).seed
          (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
              (Tile.Construction.Encoding.GridLayout.slice.embed x)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length)) = some centerTile ∧
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf centerTile =
            some u) ∨
      Nonempty (SourceSelection cert x u) := by sorry

end

end SourceSelection

end Intake

end Construction

end Tile
