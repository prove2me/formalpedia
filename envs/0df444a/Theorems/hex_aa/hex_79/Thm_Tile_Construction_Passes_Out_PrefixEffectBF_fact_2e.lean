-- Prove2me | Theorems.hex_aa.hex_79.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2e
-- name    : Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:07:35.94891+00:00
-- url     : https://prove2.me/theorems/aa799768-005e-5bbd-807a-4c62fe171b4b
-- title:
--   Lemma fact_2e (Passes.Out.PrefixEffectBF)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.PrefixEffectBF`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/PrefixEffectBF.lean#L87

import Definitions.hex_55.hex_40.Def_Tile_Construction_Passes_Out_PrefixEffect
import Definitions.hex_67.hex_5c.Def_Tile_Construction_Select_BF2eOut_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffectBF

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree TreeOK)

theorem fact_2e : OutPrefixEffectFact BF2e.outTable := by sorry

end PrefixEffectBF

end Out

end Passes

end Construction

end Tile
