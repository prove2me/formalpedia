-- Prove2me | Theorems.hex_87.hex_4d.Thm_Tile_Construction_Return_RetRegistration_race_rep
-- name    : Tile.Construction.Return.RetRegistration.race_rep
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:25:47.371249+00:00
-- url     : https://prove2.me/theorems/874d14df-5971-5dff-8561-ec854bc79181
-- title:
--   Lemma race_rep (Return.RetRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.RetRegistration.race_rep` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.RetRegistration`). Source docstring: A RACE55 role receiving a RET-namespace or climb label is a RET stock row. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetRegistration.lean#L107

import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_de.hex_d3.Def_Tile_Construction_Return_RetResidue
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.RetRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label inventoryTileAt)

open Tile.Construction.Return.RetNativeJ (rotD fN)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile)

open Tile.Construction.Race.Labels (theta raceTile OutHead)

noncomputable section

theorem race_rep (s : Fin 4) (r : Role) (f : Direction 3) (y : String)
    (hy : RetNs y ∨ y = "c43-r1-win-climb[in]") (hyh : '#' ∉ y.toList)
    (h : raceTile 2 s r f = some ((y ++ tag s) ++ Tile.Construction.Frames.Frozen.suffix 2)) :
    ∃ k, k < 305 ∧ raceTile 2 s r = fS 2 s (inventoryTileAt k) := by sorry

end

end RetRegistration

end Return

end Construction

end Tile
