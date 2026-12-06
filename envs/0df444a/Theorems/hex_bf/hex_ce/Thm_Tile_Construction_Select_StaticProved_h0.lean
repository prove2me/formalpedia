-- Prove2me | Theorems.hex_bf.hex_ce.Thm_Tile_Construction_Select_StaticProved_h0
-- name    : Tile.Construction.Select.StaticProved.h0
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:33:42.425355+00:00
-- url     : https://prove2.me/theorems/bfce6816-b254-5796-822a-1188b096ef2a
-- title:
--   Lemma h0 (Select.StaticProved)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.StaticProved.h0` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.StaticProved`). Source docstring: **H0 (`Facts.h0`).** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StaticProved.lean#L75

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.StaticProved

open Tile.Construction.Select.Select (Data Row)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

theorem h0 (k : Fin 4) : Tile.Construction.Select.Fibres.SpellNamespaced k := by sorry

end StaticProved

end Select

end Construction

end Tile
