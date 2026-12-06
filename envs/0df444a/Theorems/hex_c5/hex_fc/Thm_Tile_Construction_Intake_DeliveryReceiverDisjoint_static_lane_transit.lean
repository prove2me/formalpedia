-- Prove2me | Theorems.hex_c5.hex_fc.Thm_Tile_Construction_Intake_DeliveryReceiverDisjoint_static_lane_transit
-- name    : Tile.Construction.Intake.DeliveryReceiverDisjoint.static_lane_transit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:04:25.302259+00:00
-- url     : https://prove2.me/theorems/c5fccd30-302b-5fd7-a46f-34d5aafa7019
-- title:
--   Lemma static_lane_transit (Intake.DeliveryReceiverDisjoint)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryReceiverDisjoint.static_lane_transit` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryReceiverDisjoint`). Source docstring: The exact parity-specific transit footprint follows from the static window. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryReceiverDisjoint.lean#L158

import Definitions.hex_91.hex_e0.Def_Tile_Construction_Head_EvenTemplates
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

theorem static_lane_transit {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (c : ReceiverContext code) (hO : O_at code hcode hseed ρ bay x)
    (hne : ρ.word.sender≠c.receiver)
    (hedge : (ρ.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side) bay)=
      Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)
    (hcube : InCube code c.receiver x.position) (q : Position 3)
    (hp : x.position=c.place q) (hy : -1≤q 1) :
    Tile.Construction.Chain.RetentionHome.r5Transit code.tiles.length
        (Tile.Construction.Head.EvenTemplates.evenTemplates code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) x.position := by sorry

end

end DeliveryReceiverDisjoint

end Intake

end Construction

end Tile
