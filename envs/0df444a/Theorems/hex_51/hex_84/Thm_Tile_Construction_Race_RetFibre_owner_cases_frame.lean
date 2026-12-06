-- Prove2me | Theorems.hex_51.hex_84.Thm_Tile_Construction_Race_RetFibre_owner_cases_frame
-- name    : Tile.Construction.Race.RetFibre.owner_cases_frame
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:19:31.522965+00:00
-- url     : https://prove2.me/theorems/51847b4b-88f5-5f0a-a2fe-b7648d99aa7a
-- title:
--   Lemma owner_cases_frame (Race.RetFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Race.RetFibre.owner_cases_frame` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Race.RetFibre`). Source docstring: **Every U0 tile carrying a side-tagged RET-namespace or climb label is a repaired RET row, a RACE55 role or the side gate, of the label's side and frame.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Race/RetFibre.lean#L112

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Race.RetFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (rotD fN sideName)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily sIn sOut sInLabel sOutLabel)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Race.Labels

open Tile.Construction.Race.Spell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

set_option linter.constructorNameAsVariable false in
theorem owner_cases_frame (x : PhysicalTile 3 String) (hx : x ∈ r5Inventory.stock)
    (d : Direction 3) (y : String) (s j0 : Fin 4) (hy : '#' ∉ y.toList)
    (hR : RetNs y ∨ y = "c43-r1-win-climb[in]")
    (h : x d = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix j0)) :
    (∃ i : Fin 305, i ∈ w11 ++ realC ++ realD ∧ i.val ≠ 199 ∧
        x = fN j0 s (inventoryTileAt i.val)) ∨
    (∃ r : Role, x = raceTile j0 s r) ∨
    (y = "c43-r1-ret[D,gate]" ∧ x = Tile.Construction.Frames.FrozenBgateSides.key s j0) := by sorry

end RetFibre

end Race

end Construction

end Tile
