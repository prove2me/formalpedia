-- Prove2me | Theorems.hex_c4.hex_6d.Thm_Tile_Construction_Passes_Tdm_ComponentOrient_spellGM_TM_transport
-- name    : Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_TM_transport
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:49:16.867101+00:00
-- url     : https://prove2.me/theorems/c46d50eb-abec-4386-9c1c-c7218c46075a
-- title:
--   Lemma spellGM_TM_transport (Passes.Tdm.ComponentOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.ComponentOrient.spellGM_TM_transport` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.ComponentOrient`). Source docstring: The conclusion follows from equal actual spellings, including under one shear. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ComponentOrient.lean#L202

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp)

open Tile.Construction.Passes.Tdm.StationRef (spellM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvStationOrient (EndsBr)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem spellGM_TM_transport (jm : Pass) (μ : Mode) (γ : GLab)
    (hγ : CanonN γ = true) (jr : Pass) (ν : Mode) (p : Bool)
    (l : LR) (hl : Shallow l) (h : spellGM jm μ γ = spellTM jr ν p l) :
    spellG (setP (castP jm) γ) = spellT (castP jr) p l := by sorry

end ComponentOrient

end Tdm

end Passes

end Construction

end Tile
