-- Prove2me | Theorems.hex_6b.hex_be.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_route_hit
-- name    : Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:49:00.221919+00:00
-- url     : https://prove2.me/theorems/6bbea65b-8a3b-55c5-9656-3757847d08f0
-- title:
--   Lemma tdm_route_hit (Passes.Tdm.CrossOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.CrossOrient`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/CrossOrient.lean#L784

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.CrossOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab)

open Tile.Construction.Family.FOrientCore (Functional Safe OrientedBy)

open Tile.Construction.Passes.Tdm.ComponentOrient (RecvTdm)

open Tile.Construction.Passes.Tdn.ComponentOrient (RecvTdn)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM RecvM)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi modeStr)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

namespace LftClean

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

variable (c : Char) (hc : c = 'M' ∨ c = 'Y')

include hc

end LftClean

theorem tdm_route_hit (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (p : Bool)
    (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    'M' ∈ (spellTM j mu p l).toList ∨ 'Y' ∈ (spellTM j mu p l).toList := by sorry

end CrossOrient

end Tdm

end Passes

end Construction

end Tile
