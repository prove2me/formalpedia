-- Prove2me | Theorems.hex_5a.hex_83.Thm_Tile_Construction_Family_OwnedFamAssembly_owned_odd_of_parts
-- name    : Tile.Construction.Family.OwnedFamAssembly.owned_odd_of_parts
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:21:16.558796+00:00
-- url     : https://prove2.me/theorems/5a835702-5364-53fc-a78e-2f2b3c54ce32
-- title:
--   Lemma owned_odd_of_parts (Family.OwnedFamAssembly)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamAssembly.owned_odd_of_parts` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamAssembly`). Source docstring: **The owned law of a source in the odd Q6SER namespace, from the five open families.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamAssembly.lean#L51

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamAssembly

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamCbp

variable {La : Type} [DecidableEq La]

theorem owned_odd_of_parts (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop)
    (hP : Presents (HeadIn HOdd) f σ Dom X)
    (hdrp : ∀ j, FamOwned S f σ Dom X (.drp j))
    (hf : ∀ j, FamOwned S f σ Dom X (.f j))
    (hq6d : ∀ j, FamOwned S f σ Dom X (.q6d j))
    (hq6e : ∀ j, FamOwned S f σ Dom X (.q6e j))
    (hz10b : ∀ j, FamOwned S f σ Dom X (.z10b j)) :
    OwnedX S f σ Dom X := by sorry

end OwnedFamAssembly

end Family

end Construction

end Tile
