-- Prove2me | Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
-- name    : Tile.Construction.Family.OwnedFamRet.retSide_grammar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:50:07.753181+00:00
-- url     : https://prove2.me/theorems/592d9cfe-76ea-428f-83b3-ffcfe2c8f543
-- title:
--   Lemma retSide_grammar (Family.OwnedFamRet)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamRet.retSide_grammar` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamRet`). Source docstring: **RET_SIDE**: every face label has a stripped stem. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamRet.lean#L178

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamRet

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem retSide_grammar (s : Fin 3) (j : Fin 4) :
    StemGrammar strippedStems (Inv.family (.retSide s j)) := by sorry

end OwnedFamRet

end Family

end Construction

end Tile
