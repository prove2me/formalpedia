-- Prove2me | Theorems.hex_69.hex_26.Thm_Tile_Construction_Intake_ProspectiveReceiverAmbient_desired_occupied_q6
-- name    : Tile.Construction.Intake.ProspectiveReceiverAmbient.desired_occupied_q6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:19:11.5061+00:00
-- url     : https://prove2.me/theorems/692643a5-b8a2-591d-b7dc-bda24aa8797e
-- title:
--   Lemma desired_occupied_q6 (Intake.ProspectiveReceiverAmbient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.ProspectiveReceiverAmbient.desired_occupied_q6` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.ProspectiveReceiverAmbient`). Source docstring: The complete desired-list ambient comparison reduces to the actual Q6 geometry; this classification makes no assertion that the future receiver, HEAD, claim or TAKE is already registered. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ProspectiveReceiverAmbient.lean#L354

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiverAmbient

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership Tile.Construction.Seed.Interior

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

theorem desired_occupied_q6 (cert : LineageCertificate code hcode hseed G alpha)
    (c : ReceiverContext code) (hy : alpha.1 c.receiver=none)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        c take)
    (a : Tile.Construction.Intake.DesiredTakeContinuation.Move)
    (ha : a ∈ Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed) c take)
    (tile : TileType 3 (GluePort String)) (hp : G.1 a.1=some tile) :
    ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
      a=ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index) := by sorry

end

end ProspectiveReceiverAmbient

end Intake

end Construction

end Tile
