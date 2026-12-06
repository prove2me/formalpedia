-- Prove2me | Theorems.hex_9f.hex_54.Thm_Tile_Construction_Intake_ProspectiveReceiver_specified_take_exists
-- name    : Tile.Construction.Intake.ProspectiveReceiver.specified_take_exists
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:22:57.793427+00:00
-- url     : https://prove2.me/theorems/9f546ece-c8bd-5bc4-95a2-d6f7a3a57b9c
-- title:
--   Lemma specified_take_exists (Intake.ProspectiveReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.ProspectiveReceiver.specified_take_exists` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.ProspectiveReceiver`). Source docstring: A bay facing the requested target constructs a TAKE of that exact binding tile. The seed-source branch is outside this nonseed SourceSelection factory. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/ProspectiveReceiver.lean#L217

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.SourceSelection

open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide exitSide)

open Tile.Construction.Passes.Out.CarriedWord (outMarks)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)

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

variable {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}

variable {x : Position 2} {u : TileType 2 (GluePort code.Label)}

theorem specified_take_exists (y : Position 2) (e : Direction 2)
    (sel : SourceSelection cert (Position.translate e.step y) u) (bay : Fin 3)
    (hface : destination (edge sel bay) = y)
    (futureGate futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (futureVersion : Nat)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hb : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e) :
    ∃ (take : SelectStationRole) (j : Fin code.tiles.length),
      let c := context sel bay futureGate futureHead futureVersion
      let k := Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length
        (sel.root.chosen.val + 1) (edge sel bay).2 j.val
      Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed c take ∧ take.IsTake ∧
      k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
      Tile.Construction.Select.Sites.cand code code.tiles.length (2 + c.side) k = some t ∧
      Tile.Construction.Intake.DeliveryLinks.Serial
          (Tile.Construction.Progress.CaseEntry.entryScript
          (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take)) ∧
      ∀ (X : RawAssembly 3 (GluePort String)),
        X (c.centre hcode hseed) = some c.claimTile →
        (∀ a ∈ Tile.Construction.Progress.CaseEntry.entryScript
            (Tile.Construction.Progress.CaseEntrySf.rolesThroughTake take), X a.1 = some a.2) →
        (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
            y = some t := by sorry

end

end ProspectiveReceiver

end Intake

end Construction

end Tile
