-- Prove2me | Theorems.hex_d9.hex_43.Thm_Tile_Construction_Intake_Chain_q6_chain
-- name    : Tile.Construction.Intake.Chain.q6_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:14:10.654374+00:00
-- url     : https://prove2.me/theorems/d9437188-bbbd-5440-902e-11895ae19de9
-- title:
--   Lemma q6_chain (Intake.Chain)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.Chain.q6_chain` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.Chain`). Source docstring: **The Q6 part of the intake script is a positive chain.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/Chain.lean#L166

import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Definitions.hex_fd.hex_dc.Def_Tile_Gadgets_Competition_CounterRoute
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Gadgets.Competition (PositiveBond)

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

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem q6_chain (c : ReceiverContext code) :
    List.IsChain (Link hcode hseed)
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)) := by sorry

end

end Chain

end Intake

end Construction

end Tile
