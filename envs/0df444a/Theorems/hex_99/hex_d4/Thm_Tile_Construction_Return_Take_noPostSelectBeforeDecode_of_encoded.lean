-- Prove2me | Theorems.hex_99.hex_d4.Thm_Tile_Construction_Return_Take_noPostSelectBeforeDecode_of_encoded
-- name    : Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:26:26.541328+00:00
-- url     : https://prove2.me/theorems/99d40af5-f028-5a74-804b-a02b4c9d6b68
-- title:
--   Lemma noPostSelectBeforeDecode_of_encoded (Return.Take)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.Take`). Source docstring: **NoPostSelectBeforeDecode** from lane (A)'s input encoding alone. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/Take.lean#L265

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
import Definitions.hex_db.hex_54.Def_Tile_Construction_Take_Decode_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem noPostSelectBeforeDecode_of_encoded
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed) :
    Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed := by sorry

end

end Take

end Return

end Construction

end Tile
