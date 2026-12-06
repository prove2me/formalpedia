-- Prove2me | Theorems.hex_c7.hex_3f.Thm_Tile_Construction_Tower_LineageTransport_source_comp
-- name    : Tile.Construction.Tower.LineageTransport.source_comp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:11:27.995837+00:00
-- url     : https://prove2.me/theorems/c73f83b1-de4c-5b34-a51c-516f01add934
-- title:
--   Lemma source_comp (Tower.LineageTransport)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.LineageTransport.source_comp` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.LineageTransport`). Source docstring: Composition for the fixed authenticated sum uses its actual five constructors; the native source branches retain their pending refinements. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/LineageTransport.lean#L657

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

theorem source_comp (f g : Nat → Nat) (first middle last : AuthSource code hcode hseed)
    (leading : SourceTransport.Source f first middle)
    (trailing : SourceTransport.Source g middle last) :
    SourceTransport.Source (g ∘ f) first last := by sorry

end

end LineageTransport

end Tower

end Construction

end Tile
