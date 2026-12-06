-- Prove2me | Theorems.hex_83.hex_67.Thm_Tile_Construction_Select_Select_BF3e_out_side_right_1
-- name    : Tile.Construction.Select.Select.BF3e.out_side_right_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:14:28.577934+00:00
-- url     : https://prove2.me/theorems/836796bd-12a8-49d4-bb12-512d9e909c53
-- title:
--   Side 3 OUT right check for rows with indices 128 through 255
-- statement:
--   The rows with indices 128 through 255 present in the side-0 OUT table, with zero-based indexing, all satisfy this check. Each row whose digit count is two has digit below four, and undoing the side-3 relabeling of its code gives an entry in the full side-3 OUT table at the same state. Rows with any other digit count satisfy this check automatically.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3eOut.lean#L53 This range certificate instantiates the right row predicate of `Data.outSideB` in the frozen Lean source.

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_14.hex_bd.Def_Tile_Construction_Select_BF3eInstance
import Definitions.hex_33.hex_2a.Def_Tile_Construction_Select_BF3eOut
import Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_side_right_1 :
    ((((outCodeOf BF.outCode).take 256).drop (1 * 128)).take 128).all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode (outCodeOf outCode) (outUnlabel (3 : Fin 4) y.1) = some y.2))) = true := by sorry

end BF3e

end Select

end Select

end Construction

end Tile
