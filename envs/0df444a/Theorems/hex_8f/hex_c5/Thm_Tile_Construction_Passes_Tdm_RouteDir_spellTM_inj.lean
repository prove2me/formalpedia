-- Prove2me | Theorems.hex_8f.hex_c5.Thm_Tile_Construction_Passes_Tdm_RouteDir_spellTM_inj
-- name    : Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:16:04.923128+00:00
-- url     : https://prove2.me/theorems/8fc5fb99-1ca7-454a-9cba-8289d7b7cafb
-- title:
--   Lemma spellTM_inj (Passes.Tdm.RouteDir)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.RouteDir.spellTM_inj` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.RouteDir`). Source docstring: Independently quantified source contexts; only LR equality is concluded. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/RouteDir.lean#L276

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT)

open Tile.Construction.Family.FOrientCore (Functional)

theorem spellTM_inj
    (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (h : spellTM j μ p l = spellTM j' μ' p' l') :
    l = l' := by sorry

end RouteDir

end Tdm

end Passes

end Construction

end Tile
