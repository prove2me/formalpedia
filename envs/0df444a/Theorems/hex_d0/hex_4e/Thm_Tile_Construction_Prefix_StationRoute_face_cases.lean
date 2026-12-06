-- Prove2me | Theorems.hex_d0.hex_4e.Thm_Tile_Construction_Prefix_StationRoute_face_cases
-- name    : Tile.Construction.Prefix.StationRoute.face_cases
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:53:44.824845+00:00
-- url     : https://prove2.me/theorems/d04ebc0f-8c68-5291-b186-ee4b2b4f0229
-- title:
--   Lemma face_cases (Prefix.StationRoute)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.StationRoute.face_cases` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.StationRoute`). Source docstring: **Face cases.** Every nonblank face of a non-terminal occurrence is its designated input, its checked output, or (only at EN, `k = 4`) the branch output of the other read bit. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationRoute.lean#L342

import Definitions.hex_f3.hex_68.Def_Tile_Construction_Prefix_StationRoute_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationSupport

open Tile.Construction.Family.OwnedSource (SL occAtG)

theorem face_cases (s : State) (b : Bool) (k : ℕ) (hk : k + 1 < (route s b).length)
    (d : Direction 3) (hd : ((route s b)[k]).2 d ≠ none) :
    d = inDir s b k ∨ d = outDir s b k ∨ (k = 4 ∧ d = enOther b) := by sorry

end StationRoute

end Prefix

end Construction

end Tile
