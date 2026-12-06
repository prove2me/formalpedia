-- Prove2me | Theorems.hex_5c.hex_d2.Thm_Tile_Construction_Family_CensusB_z10b_free
-- name    : Tile.Construction.Family.CensusB.z10b_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:25:48.629587+00:00
-- url     : https://prove2.me/theorems/5cd2895c-2190-4611-ab3d-f50e748c22ec
-- title:
--   Lemma z10b_free (Family.CensusB)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.CensusB.z10b_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.CensusB`). Source docstring: **`.z10b` is free of the RET namespace**, every frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CensusB.lean#L363

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.CensusB

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Return.RetLabels (RetNs)

open Tile.Construction.Family.CensusA

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end FLCZ10B

open FLCZ10B in
theorem z10b_free (j : Fin 4) : RetFree (.z10b j) := by sorry

end CensusB

end Family

end Construction

end Tile
