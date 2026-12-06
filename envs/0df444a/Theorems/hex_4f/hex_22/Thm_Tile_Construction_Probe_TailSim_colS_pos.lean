-- Prove2me | Theorems.hex_4f.hex_22.Thm_Tile_Construction_Probe_TailSim_colS_pos
-- name    : Tile.Construction.Probe.TailSim.colS_pos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:29:10.023958+00:00
-- url     : https://prove2.me/theorems/4f228a6b-c279-5ae2-b488-b1dd8b7f65a5
-- title:
--   Lemma colS_pos (Probe.TailSim)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.TailSim.colS_pos` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.TailSim`). Source docstring: The column pieces have the cells of the structural reset paths. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/TailSim.lean#L97

import Definitions.hex_bd.hex_26.Def_Tile_Construction_Prefix_ProbeTailDrivers
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem colS_pos (s : Fin 4) (p : Parity) (first : Bool) :
    (colS s p first).map Prod.fst = (mv (Tile.Construction.Probe.Reset.colT p first)).map
        Prod.fst := by sorry

end TailSim

end Probe

end Construction

end Tile
