-- Prove2me | Theorems.hex_49.hex_f1.Thm_Tile_Construction_Passes_Tdn_ComponentOrient_tdn_oriented
-- name    : Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:58:41.270963+00:00
-- url     : https://prove2.me/theorems/49f17128-1d66-5c13-b496-4375024f10a7
-- title:
--   Lemma tdn_oriented (Passes.Tdn.ComponentOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.ComponentOrient`). Source docstring: **Every TDN tile is oriented on its receiving face**, which carries a label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/ComponentOrient.lean#L260

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL Shp CanonN NSN)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem tdn_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    ∃ i, OrientedBy RecvTdn t i ∧ (t i).isSome = true := by sorry

end ComponentOrient

end Tdn

end Passes

end Construction

end Tile
