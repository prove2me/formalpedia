-- Prove2me | Theorems.hex_d6.hex_3a.Thm_Tile_Construction_Passes_Delay_ReturnParents_segments_head_chain
-- name    : Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:06:48.845033+00:00
-- url     : https://prove2.me/theorems/d63a568f-e6ed-521a-9bee-dd292dc4e556
-- title:
--   Lemma segments_head_chain (Passes.Delay.ReturnParents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.ReturnParents.segments_head_chain` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.ReturnParents`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/ReturnParents.lean#L558

import Definitions.hex_06.hex_b4.Def_Tile_Construction_Passes_Delay_ReturnParents
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem segments_head_chain (F : MoveMap refDly.glue)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (L m : Nat) (hm : m ≤ L) :
    BondChain ((segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).map F.apply) ∧
    (segments μ p (keyOf s) L m ++ hd μ p (keyOf s)).head? =
      some (if m=0 then hdFirst μ p (keyOf s)
        else lowFirst μ p (keyOf s) (decide (m=L)) m) := by sorry

end

end ReturnParents

end Delay

end Passes

end Construction

end Tile
