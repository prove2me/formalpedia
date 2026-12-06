-- Prove2me | Theorems.hex_ad.hex_80.Thm_Tile_Construction_Seed_ReceiverAmbient_vacant
-- name    : Tile.Construction.Seed.ReceiverAmbient.vacant
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:58:14.805338+00:00
-- url     : https://prove2.me/theorems/ad8089f5-7dad-5987-a0f6-2bc1f359b47a
-- title:
--   Lemma vacant (Seed.ReceiverAmbient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.ReceiverAmbient.vacant` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.ReceiverAmbient`). Source docstring: Complete desired-list vacancy in the original ambient assembly, for both finite and omega lineage certificates. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/ReceiverAmbient.lean#L59

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Definitions.hex_4d.hex_ca.Def_Tile_Construction_Seed_DesiredReceiver
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.ReceiverAmbient

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Seed.DesiredReceiver (context)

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

theorem vacant (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : EntryRef)
    (hy : alpha.1 (seedQ6Receiver code hseed branch)=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take) :
    ∀ a∈Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take,G.1 a.1=none := by sorry

end

end ReceiverAmbient

end Seed

end Construction

end Tile
