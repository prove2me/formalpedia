-- Prove2me | Theorems.hex_bc.hex_d3.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_lift1_pass_cells
-- name    : Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:09:56.537904+00:00
-- url     : https://prove2.me/theorems/bcd33f76-6bb9-4e7d-8bf8-3336408360a3
-- title:
--   Lemma lift1_pass_cells (Passes.Lift.PaintLiftGeom)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Lift.PaintLiftGeom`). Source docstring: **The source LIFT_1 pass sits on `liftPass` with the controller's shapes.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/PaintLiftGeom.lean#L213

import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

theorem lift1_pass_cells (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    (shearedPass p k bits).map cellOf = liftPass (tabOdd p) (shapes p initial bits) := by sorry

end

end PaintLiftGeom

end Lift

end Passes

end Construction

end Tile
