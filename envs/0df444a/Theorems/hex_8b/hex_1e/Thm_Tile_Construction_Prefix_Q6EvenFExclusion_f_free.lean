-- Prove2me | Theorems.hex_8b.hex_1e.Thm_Tile_Construction_Prefix_Q6EvenFExclusion_f_free
-- name    : Tile.Construction.Prefix.Q6EvenFExclusion.f_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:13:16.128477+00:00
-- url     : https://prove2.me/theorems/8b1e5744-5113-5c99-a75b-8031ed0fbeb7
-- title:
--   Lemma f_free (Prefix.EvenFFree)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.Q6EvenFExclusion.f_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenFFree`). Source docstring: No installed F tile presents an even-station head on any face. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFFree.lean#L53

import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore (Free Inv InstInv)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs)

theorem f_free (j : Fin 4) : Free EvenNs (InstInv.family (.f j)) := by sorry

end Q6EvenFExclusion

end Prefix

end Construction

end Tile
