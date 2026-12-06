-- Prove2me | Theorems.hex_7c.hex_98.Thm_Tile_Construction_Seed_Interior_seed_vacant_of_deep
-- name    : Tile.Construction.Seed.Interior.seed_vacant_of_deep
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:34:24.992504+00:00
-- url     : https://prove2.me/theorems/7c98d3e3-7195-542b-bf9d-a212790981bc
-- title:
--   Lemma seed_vacant_of_deep (Seed.Interior)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.Interior.seed_vacant_of_deep` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.Interior`). Source docstring: **Deep cells of a nonseed block are vacant in the native seed.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Interior.lean#L109

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.Interior

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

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

theorem seed_vacant_of_deep {b : Position 2} (hb : b ≠ (nativeSeedInput code hseed).origin)
    {p : Position 3}
    (hp : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b)
    (hdeep : Deep code.tiles.length p) :
    (simulator code hcode hseed).seed p = none := by sorry

end

end Interior

end Seed

end Construction

end Tile
