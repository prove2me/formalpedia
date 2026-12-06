-- Prove2me | Theorems.hex_b3.hex_9a.Thm_Tile_Construction_Labels_ForeignIntakeGeometry_o_cross_window
-- name    : Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:57:14.37917+00:00
-- url     : https://prove2.me/theorems/b39a8420-4a8c-59c4-9ff9-0b7dd86fccea
-- title:
--   Lemma o_cross_window (Labels.ForeignIntakeGeometry)
-- statement:
--   Auxiliary lemma `Tile.Construction.Labels.ForeignIntakeGeometry.o_cross_window` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Labels.ForeignIntakeGeometry`). Source docstring: The exact five crossing windows for any outgoing occurrence outside its owner. This is a source-indexed geometric witness, not an asserted payload identity. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ForeignIntakeGeometry.lean#L252

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Actual

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

end Actual

theorem o_cross_window {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hout : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) :
    ∃ (s idx i : Nat) (site : Tile.Construction.Chain.RetentionHome.Site), ρ.frame.turn.val = s %
        4 ∧
      At code.tiles.length ρ bay s idx i x.source.context x.frame ∧
      Tile.Construction.Chain.CrossSplit.siteLeg code.tiles.length site =
          chainLegAt code.tiles.length bay idx ∧
      (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).lo ≤ (i : Int) ∧
      (i : Int) ≤ (Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).hi ∧
      Tile.Construction.Chain.Footprint.stdBox code.tiles.length
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1) ∧
      x.position = Tile.Construction.Chain.RetentionHome.place code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
        ((Tile.Construction.Chain.RetentionHome.leg code.tiles.length site).place (i : Int)
          (Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1)) := by sorry

end

end ForeignIntakeGeometry

end Labels

end Construction

end Tile
