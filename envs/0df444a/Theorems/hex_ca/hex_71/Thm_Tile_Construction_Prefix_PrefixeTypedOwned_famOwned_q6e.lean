-- Prove2me | Theorems.hex_ca.hex_71.Thm_Tile_Construction_Prefix_PrefixeTypedOwned_famOwned_q6e
-- name    : Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:58:21.298503+00:00
-- url     : https://prove2.me/theorems/ca71bb3c-3cbd-5779-91a8-6b4718943ec3
-- title:
--   Lemma famOwned_q6e (Prefix.PrefixeTypedOwned)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.PrefixeTypedOwned`). Source docstring: **The per-family receiver law of `.q6e j`** for any source presenting only labels of the fine odd namespace on the non-exempt faces of its domain. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixeTypedOwned.lean#L114

import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Construction.Prefix.State (State)

variable {La : Type} [DecidableEq La]

theorem famOwned_q6e {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn oddHeads) f σ Dom X) (j : Fin 4) (hrep : Repoint j) :
    FamOwned S f σ Dom X (.q6e j) := by sorry

end PrefixeTypedOwned

end Prefix

end Construction

end Tile
