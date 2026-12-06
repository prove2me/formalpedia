-- Prove2me | Theorems.hex_c6.hex_a6.Thm_Tile_Construction_Tower_PreSeedForeignApart_occupant_own
-- name    : Tile.Construction.Tower.PreSeedForeignApart.occupant_own
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:19:29.256812+00:00
-- url     : https://prove2.me/theorems/c6a65339-b83b-53a0-9b4b-0eaf509c1c1c
-- title:
--   Lemma occupant_own (Tower.PreSeedForeignApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.PreSeedForeignApart.occupant_own` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.PreSeedForeignApart`). Source docstring: **Every occupied delivery-prefix site holds an actual old occurrence owned by the source block**, at that site with that tile (finite or omega history). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PreSeedForeignApart.lean#L158

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.PreSeedForeignApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership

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

theorem occupant_own (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y = none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : EntryRef) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    {t : TileType 3 (GluePort String)} (hG : G.1 a.1 = some t) :
    ∃ o : cert.history.NonseedOccurrence,
      (cert.history.placement o).position = a.1 ∧ (cert.history.placement o).tile = t ∧
      (cert.ancestry.registration o).source.owner = sel.root.word.sender := by sorry

end

end PreSeedForeignApart

end Tower

end Construction

end Tile
