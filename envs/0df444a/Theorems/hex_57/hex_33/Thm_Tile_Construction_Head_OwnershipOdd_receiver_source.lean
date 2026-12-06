-- Prove2me | Theorems.hex_57.hex_33.Thm_Tile_Construction_Head_OwnershipOdd_receiver_source
-- name    : Tile.Construction.Head.OwnershipOdd.receiver_source
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:28:00.168834+00:00
-- url     : https://prove2.me/theorems/57339f66-48fa-5096-87b5-923f76edc5d6
-- title:
--   Lemma receiver_source (Head.OwnershipOdd)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.OwnershipOdd.receiver_source` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.OwnershipOdd`). Source docstring: Every actual P5-repaired receiver of an odd HEAD output has a source in the same-frame complete Z10B base, with its xm face preserved. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/OwnershipOdd.lean#L199

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Head.OwnershipOdd

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem receiver_source (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn xp).opposite = some (Tile.Construction.Frames.Frozen.label turn
        headLabel)) :
    ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      x = Tile.Construction.Frames.Frozen.tile turn y ∧ y xm = some headLabel := by sorry

end OwnershipOdd

end Head

end Construction

end Tile
