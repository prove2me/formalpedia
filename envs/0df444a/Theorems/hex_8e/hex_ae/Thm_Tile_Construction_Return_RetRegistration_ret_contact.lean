-- Prove2me | Theorems.hex_8e.hex_ae.Thm_Tile_Construction_Return_RetRegistration_ret_contact
-- name    : Tile.Construction.Return.RetRegistration.ret_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:44:47.945818+00:00
-- url     : https://prove2.me/theorems/8eaee1a8-c399-4d40-8049-3e67cc9210e0
-- title:
--   Lemma ret_contact (Return.RetRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.RetRegistration.ret_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.RetRegistration`). Source docstring: **Receiver contact of every RET role.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetRegistration.lean#L346

import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_f2.hex_63.Def_Tile_Construction_Select_InteriorLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.InteriorLift Tile.Construction.Tower.PredCell

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels (theta raceTile OutHead)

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

theorem ret_contact (r : ReceiverContext code) (i : Fin (r.retMoves hcode hseed).length) :
    ReceiverContact (hcode := hcode) (hseed := hseed) r (.ret i) := by sorry

end

end RetRegistration

end Return

end Construction

end Tile
