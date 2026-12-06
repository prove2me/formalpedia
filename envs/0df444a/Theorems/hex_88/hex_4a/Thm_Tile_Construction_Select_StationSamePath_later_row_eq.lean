-- Prove2me | Theorems.hex_88.hex_4a.Thm_Tile_Construction_Select_StationSamePath_later_row_eq
-- name    : Tile.Construction.Select.StationSamePath.later_row_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:44:07.140541+00:00
-- url     : https://prove2.me/theorems/884abdb7-22b3-4d59-a3fc-d1444dbc36db
-- title:
--   Lemma later_row_eq (Select.StationSamePath)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.StationSamePath.later_row_eq` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.StationSamePath`). Source docstring: **A station of a later column has the continuation's row.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StationSamePath.lean#L232

import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.StationSamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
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

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem later_row_eq (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length)
    (tr : Tile.Construction.Prefix.Source.SelectColumn sel.role.side sel.role.odd sel.role.word.bits
        col)
    (hcol : sel.role.column.val < col.val)
    (hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+: tr.writtenPrefix) :
    tr.row = (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row := by sorry

end

end StationSamePath

end Select

end Construction

end Tile
