-- Prove2me | Theorems.hex_59.hex_e2.Thm_Tile_Construction_Seed_DesiredReceiver_seedContextAndSpecifiedTake_of_seedCentre
-- name    : Tile.Construction.Seed.DesiredReceiver.seedContextAndSpecifiedTake_of_seedCentre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:58:10.05435+00:00
-- url     : https://prove2.me/theorems/59e2440e-d5a8-55ac-940f-b60044cbb932
-- title:
--   Lemma seedContextAndSpecifiedTake_of_seedCentre (Seed.DesiredReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.DesiredReceiver.seedContextAndSpecifiedTake_of_seedCentre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.DesiredReceiver`). Source docstring: A positive requested bond from the actual literal seed-centre branch selects an active facing native branch, its original-word receiver context, and a TAKE whose completed desired list decodes the requested tile. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/DesiredReceiver.lean#L209

import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Definitions.hex_4d.hex_ca.Def_Tile_Construction_Seed_DesiredReceiver
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.DesiredReceiver

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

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

theorem seedContextAndSpecifiedTake_of_seedCentre (y : Position 2) (e : Direction 2)
    (t u : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some u)
    (futureHead : EntryRef) :
    ∃ branch : Fin 4,
      (nativeSeedInput code hseed).mask hcode branch=true ∧
      (context (hcode := hcode) (hseed := hseed) branch futureHead).receiver=y ∧
      Tile.Construction.Invariant.ReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed)
        (context (hcode := hcode) (hseed := hseed) branch futureHead) ∧
      ∃ (take : SelectStationRole) (k : Nat),
        Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
            (context (hcode := hcode) (hseed := hseed) branch futureHead) take ∧
        take.IsTake ∧ k<Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
        take.column.val=Tile.Construction.Select.Sites.siteBit code.tiles.length
            (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
        Tile.Construction.Select.Sites.cand code code.tiles.length
          (2+(context (hcode := hcode) (hseed := hseed) branch futureHead).side) k=some t ∧
        ∀ X : RawAssembly 3 (GluePort String),
          (∀ a∈Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
              (hseed := hseed)
            (context (hcode := hcode) (hseed := hseed) branch futureHead) take,X a.1=some a.2) →
          (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
              X y=some t := by sorry

end

end DesiredReceiver

end Seed

end Construction

end Tile
