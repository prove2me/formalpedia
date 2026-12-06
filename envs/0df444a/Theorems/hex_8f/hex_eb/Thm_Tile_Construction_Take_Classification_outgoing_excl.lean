-- Prove2me | Theorems.hex_8f.hex_eb.Thm_Tile_Construction_Take_Classification_outgoing_excl
-- name    : Tile.Construction.Take.Classification.outgoing_excl
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:29:00.040871+00:00
-- url     : https://prove2.me/theorems/8feb5063-b2af-579e-9633-56b6cc93f4e3
-- title:
--   Lemma outgoing_excl (Take.Classification)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Classification.outgoing_excl` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Classification`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Classification.lean#L178

import Definitions.hex_d8.hex_08.Def_Tile_Construction_Take_Classification
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem outgoing_excl (j : Fin 4) (piece : SourcePiece) (m : StringMove)
    (hm : m ∈ piece.moves j) : Excl m.2 := by sorry

end Classification

end Take

end Construction

end Tile
