-- Prove2me | Theorems.hex_ce.hex_83.Thm_Tile_Construction_Intake_NonseedDelivery_deliveryScript_of_prefix
-- name    : Tile.Construction.Intake.NonseedDelivery.deliveryScript_of_prefix
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:29:03.753947+00:00
-- url     : https://prove2.me/theorems/ce837707-0792-4675-8999-1b9f92442dc8
-- title:
--   Lemma deliveryScript_of_prefix (Intake.NonseedDelivery)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.NonseedDelivery.deliveryScript_of_prefix` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.NonseedDelivery`). Source docstring: Assemble both original neighbour branches. The first supplied input is the canonical bond-carrying `PreCompatible`. The second is the whole-prefix consistency supplied by lane A. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/NonseedDelivery.lean#L164

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.NonseedDelivery

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Intake.DeliveryScript Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide)

open Tile.Construction.Intake.DeliveryPrefixStock (pre)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem deliveryScript_of_prefix
    (hcompatible : Tile.Construction.Intake.DeliveryScriptLocal.PreCompatible code hcode hseed)
    (hconsistent : ∀ {G : (simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
          (Position.translate e.step y) u)
      (bay : Fin 3), destination (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
      ∀ fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef,
        Tile.Construction.Progress.ColoredOneStep.SiteConsistent (pre sel bay fork)) :
    DeliveryScript code hcode hseed := by sorry

end

end NonseedDelivery

end Intake

end Construction

end Tile
