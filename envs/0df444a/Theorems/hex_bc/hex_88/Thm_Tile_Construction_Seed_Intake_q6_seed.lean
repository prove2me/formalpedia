-- Prove2me | Theorems.hex_bc.hex_88.Thm_Tile_Construction_Seed_Intake_q6_seed
-- name    : Tile.Construction.Seed.Intake.q6_seed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:16:41.294131+00:00
-- url     : https://prove2.me/theorems/bc886102-c1c9-56d0-9aa8-96b06f9bf39e
-- title:
--   Lemma q6_seed (Seed.Intake)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.Intake.q6_seed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.Intake`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Intake.lean#L360

import Definitions.hex_33.hex_9c.Def_Tile_Construction_Seed_Intake
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem q6_seed (c : ReceiverContext code) (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (hword : Fed code hcode hseed c → c.original.bits = fedWord code hcode hseed c)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.q6 column index)).1 = none := by sorry

end

end Intake

end Seed

end Construction

end Tile
