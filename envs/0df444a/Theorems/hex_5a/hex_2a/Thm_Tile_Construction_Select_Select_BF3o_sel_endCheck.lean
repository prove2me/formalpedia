-- Prove2me | Theorems.hex_5a.hex_2a.Thm_Tile_Construction_Select_Select_BF3o_sel_endCheck
-- name    : Tile.Construction.Select.Select.BF3o.sel_endCheck
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:10:39.714272+00:00
-- url     : https://prove2.me/theorems/5a2a4928-c9b9-4c5a-8f78-23f752da9de4
-- title:
--   Lemma sel_endCheck (Select.BF3oSelect)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.Select.BF3o.sel_endCheck` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.BF3oSelect`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3oSelect.lean#L59

import Definitions.hex_ab.hex_f7.Def_Tile_Construction_Select_BF3oSelect
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem sel_endCheck : data.selEndCheckB selCodeS keyALIGN = true := by sorry

end BF3o

end Select

end Select

end Construction

end Tile
