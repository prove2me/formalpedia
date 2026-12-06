-- Prove2me | Theorems.hex_59.hex_5b.Thm_Tile_Construction_Passes_Out_OutgoingSiteApart_o_seed_vacant
-- name    : Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:15:42.749725+00:00
-- url     : https://prove2.me/theorems/595bd41b-29de-5de7-a1b0-3bc7ca71f270
-- title:
--   Lemma o_seed_vacant (Passes.Out.OutgoingSiteApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.OutgoingSiteApart`). Source docstring: **The native seed is vacant at every outgoing occurrence of a nonseed sender outside the seed block.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/OutgoingSiteApart.lean#L438

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
import Definitions.hex_21.hex_d0.Def_Tile_Construction_Passes_Out_RimBlank
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSiteApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Chain.RetentionCommit (InStrip)

open Tile.Construction.Passes.Out.RimBlank (InStripW)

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

theorem o_seed_vacant {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : O_at code hcode hseed ρ bay x)
    (hsend : ρ.word.sender ≠ (nativeSeedInput code hseed).origin)
    (hS : blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed x.position = none := by sorry

end

end OutgoingSiteApart

end Out

end Passes

end Construction

end Tile
