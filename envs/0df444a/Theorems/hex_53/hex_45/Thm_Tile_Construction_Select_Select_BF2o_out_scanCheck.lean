-- Prove2me | Theorems.hex_53.hex_45.Thm_Tile_Construction_Select_Select_BF2o_out_scanCheck
-- name    : Tile.Construction.Select.Select.BF2o.out_scanCheck
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:31.28302+00:00
-- url     : https://prove2.me/theorems/5345da04-cfa7-55dc-a0da-46677dff1c2e
-- title:
--   Lemma out_scanCheck (Select.BF2oOut)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.Select.BF2o.out_scanCheck` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.BF2oOut`). Source docstring: **The OUT symbol check** (the `BF2e` check, transferred). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2oOut.lean#L55

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_scanCheck :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true := by sorry

end BF2o

end Select

end Select

end Construction

end Tile
