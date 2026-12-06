-- Prove2me | Theorems.hex_71.hex_a6.Thm_Tile_Construction_Intake_DeliveryReceiverDisjoint_static_receiver_miss
-- name    : Tile.Construction.Intake.DeliveryReceiverDisjoint.static_receiver_miss
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:31.484165+00:00
-- url     : https://prove2.me/theorems/71a6b219-d1ff-5991-9ad4-0ce7e05cccec
-- title:
--   Lemma static_receiver_miss (Intake.DeliveryReceiverDisjoint)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryReceiverDisjoint.static_receiver_miss` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryReceiverDisjoint`). Source docstring: An outgoing atom with the receiver's incoming edge and final word misses every receiver role, without any registration of that receiver. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryReceiverDisjoint.lean#L312

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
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

theorem static_receiver_miss {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)=
      Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)
    (hword : c.original.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin ρ bay)
    (r : ReceiverRole hcode hseed c) (hp : x.position=r.move.1) : False := by sorry

end

end DeliveryReceiverDisjoint

end Intake

end Construction

end Tile
