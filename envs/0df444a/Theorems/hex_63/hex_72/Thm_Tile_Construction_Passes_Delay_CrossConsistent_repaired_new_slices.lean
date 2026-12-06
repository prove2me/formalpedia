-- Prove2me | Theorems.hex_63.hex_72.Thm_Tile_Construction_Passes_Delay_CrossConsistent_repaired_new_slices
-- name    : Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:33:39.040239+00:00
-- url     : https://prove2.me/theorems/63726dff-d70d-5f0e-b964-4450c3be5ba5
-- title:
--   Lemma repaired_new_slices (Passes.Delay.CrossConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.CrossConsistent`). Source docstring: The symbolic repaired boundary transported to the actual emitted new piece, including its real last-column offset and unchanged full tiles. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/CrossConsistent.lean#L590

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

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)

open Tile.Construction.Passes.Delay.Control (DState keyOf)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners)

open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

end RepairedLeft

theorem repaired_new_slices (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (r : StringMove)
    (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn) :
    32*(run.word.bits.length:Int)-1 ≤ r.1 0 ∧
    (r.1 0 = 32*(run.word.bits.length:Int)-1 → 2 ≤ r.1 1 ∧ r.1 1 ≤ 5) ∧
    (r.1 0 = 32*(run.word.bits.length:Int) → 2 ≤ r.1 1 ∧ r.1 1 ≤ 8) := by sorry

end CrossConsistent

end Delay

end Passes

end Construction

end Tile
