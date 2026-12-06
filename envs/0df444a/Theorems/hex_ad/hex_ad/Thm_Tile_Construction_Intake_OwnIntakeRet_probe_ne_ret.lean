-- Prove2me | Theorems.hex_ad.hex_ad.Thm_Tile_Construction_Intake_OwnIntakeRet_probe_ne_ret
-- name    : Tile.Construction.Intake.OwnIntakeRet.probe_ne_ret
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:30:43.560396+00:00
-- url     : https://prove2.me/theorems/adadc215-5aa6-591c-826a-2aedf7a564ca
-- title:
--   Lemma probe_ne_ret (Intake.OwnIntakeRet)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.OwnIntakeRet.probe_ne_ret` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.OwnIntakeRet`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/OwnIntakeRet.lean#L380

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

theorem probe_ne_ret (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.probe row index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by sorry

end Ret

end

end OwnIntakeRet

end Intake

end Construction

end Tile
