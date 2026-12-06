-- Prove2me | Theorems.hex_a0.hex_71.Thm_Tile_Construction_Intake_DeliveryOwnReceiverApart_delivery_ne_losing
-- name    : Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_losing
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:31:14.793965+00:00
-- url     : https://prove2.me/theorems/a0710710-61aa-4030-b5eb-8681bf28ffcb
-- title:
--   Lemma delivery_ne_losing (Intake.DeliveryOwnReceiverApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryOwnReceiverApart.delivery_ne_losing` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryOwnReceiverApart`). Source docstring: **The delivery prefix before the arm misses every non-claim intake role of another incoming side of the same receiver.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryOwnReceiverApart.lean#L986

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
import Definitions.hex_a6.hex_0b.Def_Tile_Construction_Return_RetSep
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryOwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Templates

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt)

open Tile.Construction.Return.RetSep (G0 G1 G2)

end Templates

section Q6

end Q6

section Parts

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

end Parts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

end Roles

section Cells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh routeM)

open Tile.Construction.Return.RetSep (G0 G1 G2)

variable {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool} {start : ℕ}

end Cells

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (c : ReceiverContext code)
  (hf : root.frame = c.selectFrame hcode hseed)

include h hf

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

end Trunk

section SelectCells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh)

open Tile.Construction.Return.RetSep (G0 G1 G2)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

end SelectCells

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem delivery_ne_losing (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (c other : ReceiverContext code) (hr : ScriptRole hcode hseed c sel.role)
    (r' : ReceiverRole hcode hseed other) (hrec : other.receiver = c.receiver)
    (hside : other.side ≠ c.side) (hi : IsIntake r') (hnc : ¬IsClaim r') :
    ∀ m ∈ delivery sel bay, m.1 ≠ r'.move.1 := by sorry

end Select

end

end DeliveryOwnReceiverApart

end Intake

end Construction

end Tile
