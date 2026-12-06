-- Prove2me | Theorems.hex_a0.hex_91.Thm_Tile_Construction_Prefix_RouteOwnership_route_owned
-- name    : Tile.Construction.Prefix.RouteOwnership.route_owned
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:38:09.31171+00:00
-- url     : https://prove2.me/theorems/a09105e8-a9ff-4e53-9c57-990bdf179065
-- title:
--   Lemma route_owned (Prefix.RouteOwnership)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.RouteOwnership.route_owned` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.RouteOwnership`). Source docstring: Whole-platform ownership for the actual route domain and route exemption, with an arbitrary frozen frame and no target-code data. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/RouteOwnership.lean#L199

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_8c.hex_c2.Def_Tile_Construction_Family_OwnedAssembly
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.RouteOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedAssembly

open Tile.Construction.Family.Owned Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedSpecial

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling (labelSpell)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem route_owned (turn : Fin 4) (t : Tile.Construction.Prefix.State.State × Bool × List Bool)
    (final : Bool) :
    Tile.Construction.Family.ExemptWorld.OwnedX Tile.Construction.Family.Owned.Sz
        (Tile.Construction.Frames.Frozen.tile turn)
      (Tile.Construction.Family.OwnedFrame.turnJ turn)
      (Tile.Construction.Family.Owned.DomRoute (Tile.Construction.Family.OwnedAssembly.srcRoute t
          final))
      (Tile.Construction.Family.Owned.XRoute (Tile.Construction.Family.OwnedAssembly.srcOcc t final)
        (Tile.Construction.Family.OwnedAssembly.srcRoute t final)) := by sorry

end RouteOwnership

end Prefix

end Construction

end Tile
