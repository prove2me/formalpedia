-- Prove2me | Theorems.hex_7e.hex_80.Thm_Tile_Construction_Intake_DeliveryPrefixStock_travelStation_stock
-- name    : Tile.Construction.Intake.DeliveryPrefixStock.travelStation_stock
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:27:04.639218+00:00
-- url     : https://prove2.me/theorems/7e809c54-67d9-5186-a5d2-d474cfe6603b
-- title:
--   Lemma travelStation_stock (Intake.DeliveryPrefixStock)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryPrefixStock.travelStation_stock` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryPrefixStock`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixStock.lean#L375

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem travelStation_stock (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelStation w p mode c).moves
        turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by sorry

end

end DeliveryPrefixStock

end Intake

end Construction

end Tile
