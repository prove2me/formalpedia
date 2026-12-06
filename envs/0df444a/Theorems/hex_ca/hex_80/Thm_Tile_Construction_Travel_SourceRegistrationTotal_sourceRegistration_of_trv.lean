-- Prove2me | Theorems.hex_ca.hex_80.Thm_Tile_Construction_Travel_SourceRegistrationTotal_sourceRegistration_of_trv
-- name    : Tile.Construction.Travel.SourceRegistrationTotal.sourceRegistration_of_trv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:29:26.961262+00:00
-- url     : https://prove2.me/theorems/ca8050f3-a822-4e65-a4df-464a034ade2e
-- title:
--   Lemma sourceRegistration_of_trv (Travel.SourceRegistrationTotal)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.SourceRegistrationTotal.sourceRegistration_of_trv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.SourceRegistrationTotal`). Source docstring: `SourceRegistration` from the single TRV-route group. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/SourceRegistrationTotal.lean#L219

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.SourceRegistrationTotal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem sourceRegistration_of_trv (h : TrvRouteGroup code hcode hseed) :
    SourceRegistration code hcode hseed := by sorry

end SourceRegistrationTotal

end Travel

end Construction

end Tile
