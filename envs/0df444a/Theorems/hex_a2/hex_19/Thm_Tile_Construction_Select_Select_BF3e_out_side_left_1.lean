-- Prove2me | Theorems.hex_a2.hex_19.Thm_Tile_Construction_Select_Select_BF3e_out_side_left_1
-- name    : Tile.Construction.Select.Select.BF3e.out_side_left_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:13:58.332802+00:00
-- url     : https://prove2.me/theorems/a2192221-84de-41ba-925d-69e41992f0bf
-- title:
--   Side 3 OUT left check for rows with indices 128 through 255
-- statement:
--   The rows with indices 128 through 255 present in the side-3 OUT table, with zero-based indexing, all satisfy this check. Each row whose digit count is two has digit below four. Relabeling its code for side 3 gives an entry in the full side-0 OUT table at the same state, and that state is absent from the designated difference-state list. Every other row passes both the OUT row check, using the full variant table, and the OUT end-scan check on that one row with the variant's terminal key.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3eOut.lean#L53 This range certificate instantiates the left row predicate of `Data.outSideB` in the frozen Lean source.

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

theorem out_side_left_1 :
    ((((outCodeOf outCode).take 256).drop (1 * 128)).take 128).all (fun x => if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode (outCodeOf BF.outCode) (outRelabel (3 : Fin 4) x.1) = some x.2) &&
        !diffStates.contains x.2
    else data.rowCheckB (gstep (outStepN (3 : Fin 4))) (admG outAdm) outAlphabet (outCodeOf outCode) x &&
      data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) [x]) = true := by sorry

end BF3e

end Select

end Select

end Construction

end Tile
