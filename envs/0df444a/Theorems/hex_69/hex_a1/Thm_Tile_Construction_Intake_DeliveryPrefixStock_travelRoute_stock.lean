-- Prove2me | Theorems.hex_69.hex_a1.Thm_Tile_Construction_Intake_DeliveryPrefixStock_travelRoute_stock
-- name    : Tile.Construction.Intake.DeliveryPrefixStock.travelRoute_stock
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:14:29.381011+00:00
-- url     : https://prove2.me/theorems/69a1ec78-e637-56a7-b5e3-aa46c18a774b
-- title:
--   Lemma travelRoute_stock (Intake.DeliveryPrefixStock)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryPrefixStock.travelRoute_stock` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryPrefixStock`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixStock.lean#L543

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

theorem travelRoute_stock (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ∀ m ∈ (Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.travelRoute w p mode key
        live).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by sorry

end

end DeliveryPrefixStock

end Intake

end Construction

end Tile
