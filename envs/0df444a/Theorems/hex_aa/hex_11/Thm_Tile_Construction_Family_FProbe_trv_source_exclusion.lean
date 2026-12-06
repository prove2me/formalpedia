-- Prove2me | Theorems.hex_aa.hex_11.Thm_Tile_Construction_Family_FProbe_trv_source_exclusion
-- name    : Tile.Construction.Family.FProbe.trv_source_exclusion
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:08:19.979601+00:00
-- url     : https://prove2.me/theorems/aa11652c-6fa0-54a1-acdf-b7865f61202c
-- title:
--   Lemma trv_source_exclusion (Family.FProbeTrv)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FProbe.trv_source_exclusion` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FProbeTrv`). Source docstring: **TRAVEL source exclusion.** Every face label of the frame-zero TRAVEL family (stations and the eleven keyed return routes) meets the combined PROBE/reset/CHAIN source grammar `SourceOK heads`: a separated literal prefix, or (keyed route labels) an unframed nonclosed key suffix. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeTrv.lean#L538

import Definitions.hex_4f.hex_7f.Def_Tile_Construction_Family_ProbeTailFCombinedTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

end FTrv

theorem trv_source_exclusion :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) := by sorry

end FProbe

end Family

end Construction

end Tile
