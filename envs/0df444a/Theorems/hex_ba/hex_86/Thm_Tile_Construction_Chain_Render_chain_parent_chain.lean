-- Prove2me | Theorems.hex_ba.hex_86.Thm_Tile_Construction_Chain_Render_chain_parent_chain
-- name    : Tile.Construction.Chain.Render.chain_parent_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:01:48.379536+00:00
-- url     : https://prove2.me/theorems/ba860b61-a9c4-5919-9411-d8880047c015
-- title:
--   Lemma chain_parent_chain (Chain.Render)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.Render.chain_parent_chain` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.Render`). Source docstring: **The frame-zero CHAIN route with its exit shares labels move by move.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Render.lean#L75

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.Render

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT exitT walkA chainPieces pmA routeA Ann)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem chain_parent_chain (n m : ℕ) :
    List.IsChain SParent (walkMovesT n m ++ [exitT n m]) := by sorry

end

end Render

end Chain

end Construction

end Tile
