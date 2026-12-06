-- Prove2me | Theorems.hex_7e.hex_d1.Thm_Tile_Construction_Family_Owners_labelName_head
-- name    : Tile.Construction.Family.Owners.labelName_head
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:40.077357+00:00
-- url     : https://prove2.me/theorems/7ed186c7-5fa3-5333-a7db-caadf2b65d17
-- title:
--   Lemma labelName_head (Family.Owners)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.Owners.labelName_head` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.Owners`). Source docstring: Every RET source label begins `c43-r1-R` (the `RET:` driver) or `c43-r1-P` (the one PRB literal). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Owners.lean#L58

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem labelName_head : ∀ k : Label,
    (Tile.Construction.Return.RoleData.labelName k).toList.take 8 = ("c43-r1-R" : String).toList ∨
      (Tile.Construction.Return.RoleData.labelName k).toList.take 8 =
          ("c43-r1-P" : String).toList := by sorry

end Owners

end Family

end Construction

end Tile
