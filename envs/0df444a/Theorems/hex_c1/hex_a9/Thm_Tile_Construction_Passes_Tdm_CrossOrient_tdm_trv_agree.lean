-- Prove2me | Theorems.hex_c1.hex_a9.Thm_Tile_Construction_Passes_Tdm_CrossOrient_tdm_trv_agree
-- name    : Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:49:08.30585+00:00
-- url     : https://prove2.me/theorems/c1a9bd90-5bc5-53ef-9c85-bcbdfc1f2e4f
-- title:
--   Lemma tdm_trv_agree (Passes.Tdm.CrossOrient)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.CrossOrient.tdm_trv_agree` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.CrossOrient`). Source docstring: TRAVEL/TDM overlap is allowed at the four original TDM/DELAY launches; their receiving direction is proved internally rather than excluded. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/CrossOrient.lean#L392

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

theorem tdm_trv_agree {L : String} {d d' : Direction 3}
    (hm : RecvTdm L d) (ht : Tile.Construction.Travel.TrvLabelDir.RecvDir L d') : d = d' := by sorry

end CrossOrient

end Tdm

end Passes

end Construction

end Tile
