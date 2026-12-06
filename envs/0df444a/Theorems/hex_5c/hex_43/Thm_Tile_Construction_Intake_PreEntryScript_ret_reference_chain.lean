-- Prove2me | Theorems.hex_5c.hex_43.Thm_Tile_Construction_Intake_PreEntryScript_ret_reference_chain
-- name    : Tile.Construction.Intake.PreEntryScript.ret_reference_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:36:54.308647+00:00
-- url     : https://prove2.me/theorems/5c43ea56-a537-5def-94d5-7f5c06595f92
-- title:
--   Lemma ret_reference_chain (Intake.PreEntryScript)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.PreEntryScript.ret_reference_chain` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.PreEntryScript`). Source docstring: The receiver RET reference certificate supplies all forward shared faces. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/PreEntryScript.lean#L130

import Definitions.hex_9e.hex_a6.Def_Tile_Construction_Intake_PreEntryScript
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.PreEntryScript

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem ret_reference_chain (n m : Nat) :
    List.IsChain Shared (Tile.Construction.Return.RetNativeJ.retRoute n m) := by sorry

end

end PreEntryScript

end Intake

end Construction

end Tile
