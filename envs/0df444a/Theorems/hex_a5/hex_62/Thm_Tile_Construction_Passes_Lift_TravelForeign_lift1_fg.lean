-- Prove2me | Theorems.hex_a5.hex_62.Thm_Tile_Construction_Passes_Lift_TravelForeign_lift1_fg
-- name    : Tile.Construction.Passes.Lift.TravelForeign.lift1_fg
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:07:18.221006+00:00
-- url     : https://prove2.me/theorems/a562fb46-ddfd-5650-a94d-acb576a78989
-- title:
--   Lemma lift1_fg (Passes.Lift.TravelForeign)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.TravelForeign.lift1_fg` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.TravelForeign`). Source docstring: **LIFT_1 passes are foreign.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/TravelForeign.lean#L116

import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TravelForeign

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Labels.LabelHead

theorem lift1_fg (j : Fin 4) (word : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key) :
    FgMoves ((SourcePiece.lift1 word p key live).moves j) := by sorry

end TravelForeign

end Lift

end Passes

end Construction

end Tile
