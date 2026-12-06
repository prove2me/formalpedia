-- Prove2me | Theorems.hex_ca.hex_32.Thm_Tile_Construction_Passes_Fan_GuideCompose_return_guide_prefix_localStep
-- name    : Tile.Construction.Passes.Fan.GuideCompose.return_guide_prefix_localStep
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:20:07.21994+00:00
-- url     : https://prove2.me/theorems/ca32593a-af84-4349-b04f-4284d2d7c914
-- title:
--   Lemma return_guide_prefix_localStep (Passes.Fan.GuideCompose)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.GuideCompose.return_guide_prefix_localStep` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.GuideCompose`). Source docstring: The patched last Lo row checks the actual first guide placement over the complete reader/store/excursion/return prefix. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/GuideCompose.lean#L108

import Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
import Definitions.hex_c4.hex_f3.Def_Tile_Construction_Passes_Fan_Receivers
import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Definitions.hex_ed.hex_8e.Def_Tile_Construction_Passes_Fan_RouteOK
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.GuideCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint

open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.ReturnLo

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.RouteOK

open Tile.Construction.Passes.Fan.StationRoute

open Tile.Construction.Passes.Fan.RouteComposition

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem return_guide_prefix_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet) (prefixOccupied p s b)
      ⟨lastLoMove p s b,xp,(guidePos 0,guideTile p (nextState s b) 0)⟩ := by sorry

end GuideCompose

end Fan

end Passes

end Construction

end Tile
