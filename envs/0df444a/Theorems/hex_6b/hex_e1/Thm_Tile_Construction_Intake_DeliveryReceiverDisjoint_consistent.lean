-- Prove2me | Theorems.hex_6b.hex_e1.Thm_Tile_Construction_Intake_DeliveryReceiverDisjoint_consistent
-- name    : Tile.Construction.Intake.DeliveryReceiverDisjoint.consistent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:18:45.469317+00:00
-- url     : https://prove2.me/theorems/6be1f83b-ee4e-510e-a517-9422b8ecb89d
-- title:
--   Lemma consistent (Intake.DeliveryReceiverDisjoint)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryReceiverDisjoint.consistent` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryReceiverDisjoint`). Source docstring: Position separation supplies the cross-list tile consistency required when the exact delivery and receiver lists are concatenated. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryReceiverDisjoint.lean#L405

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryReceiverDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Progress.FiniteEnvelope (InCube)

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

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem consistent (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork futureGate futureHead : EntryRef) (futureVersion : Nat)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
          futureVersion) take) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay ++
        Tile.Construction.Arm.Passes.armMoves sel.root bay fork,
      ∀ b ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
          (hseed := hseed)
        (Tile.Construction.Intake.ProspectiveReceiver.context sel bay futureGate futureHead
            futureVersion) take,
        a.1=b.1 → a.2=b.2 := by sorry

end

end DeliveryReceiverDisjoint

end Intake

end Construction

end Tile
