-- Prove2me | Theorems.hex_ce.hex_bc.Thm_Tile_Construction_Dispatch_OffTrunkArm_offTrunk_local
-- name    : Tile.Construction.Dispatch.OffTrunkArm.offTrunk_local
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:46:53.316131+00:00
-- url     : https://prove2.me/theorems/cebc499f-53d8-5a5f-ac6b-308f2e817028
-- title:
--   Lemma offTrunk_local (Dispatch.OffTrunkArm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Dispatch.OffTrunkArm.offTrunk_local` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Dispatch.OffTrunkArm`). Source docstring: **An off-trunk dispatch occurrence sits at a FAN-local cell of `sel.root`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/OffTrunkArm.lean#L175

import Definitions.hex_b8.hex_d2.Def_Tile_Construction_Dispatch_OffTrunkArm
import Definitions.hex_bd.hex_6b.Def_Tile_Construction_Dispatch_SamePath
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OffTrunkArm

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed delivery)

open Tile.Construction.Dispatch.SamePath (OffTrunk)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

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

section Out

open Tile.Construction.Passes.Out.BtermLiftJ

end Out

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem offTrunk_local (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
    {o : cert.history.NonseedOccurrence}
        {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) (hoff : OffTrunk bay d) :
    ∃ v, FanLocal bay v ∧ d.position = sel.root.fanFrame.place v := by sorry

end

end OffTrunkArm

end Dispatch

end Construction

end Tile
