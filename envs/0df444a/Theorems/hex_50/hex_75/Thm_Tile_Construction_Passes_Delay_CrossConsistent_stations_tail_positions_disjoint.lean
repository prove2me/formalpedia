-- Prove2me | Theorems.hex_50.hex_75.Thm_Tile_Construction_Passes_Delay_CrossConsistent_stations_tail_positions_disjoint
-- name    : Tile.Construction.Passes.Delay.CrossConsistent.stations_tail_positions_disjoint
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:25:19.382817+00:00
-- url     : https://prove2.me/theorems/50755108-baeb-544a-992a-ebc08bbb58e4
-- title:
--   Lemma stations_tail_positions_disjoint (Passes.Delay.CrossConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.CrossConsistent.stations_tail_positions_disjoint` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.CrossConsistent`). Source docstring: Separation for the complete actual station row, in source order. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/CrossConsistent.lean#L284

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.CrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

theorem stations_tail_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayTail run deposit continuing).moves turn).map Prod.fst) := by sorry

end CrossConsistent

end Delay

end Passes

end Construction

end Tile
