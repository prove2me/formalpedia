-- Prove2me | Theorems.hex_d7.hex_72.Thm_Tile_Construction_Orientation_SelectKeyedEvenBoundary_station_keyed_match_pred
-- name    : Tile.Construction.Orientation.SelectKeyedEvenBoundary.station_keyed_match_pred
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:16.856386+00:00
-- url     : https://prove2.me/theorems/d772b928-356e-5a7f-b7df-6871775b7beb
-- title:
--   Lemma station_keyed_match_pred (Orientation.SelectKeyedEvenBoundary)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectKeyedEvenBoundary.station_keyed_match_pred` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectKeyedEvenBoundary`). Source docstring: The smallest orientation consequence: an arbitrary keyed spelling can match an actual even station only on that occurrence's native input. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectKeyedEvenBoundary.lean#L34

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedEvenBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectOccurrence

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

theorem station_keyed_match_pred {k : Fin 4} (o : EvenOccurrence k)
    (e : Direction 3) (l : Label) (hface : o.sourceTile e = some l)
    (parity : Bool) (key : Key) (p : Port)
    (hspell : Tile.Construction.Family.SelectKeyedRoute.spell k parity key p =
      Tile.Construction.Family.SelectSpelling.spell k (false, l)) : e = o.sourcePred := by sorry

end SelectKeyedEvenBoundary

end Orientation

end Construction

end Tile
