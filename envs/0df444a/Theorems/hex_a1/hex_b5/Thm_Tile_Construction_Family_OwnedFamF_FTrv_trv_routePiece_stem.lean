-- Prove2me | Theorems.hex_a1.hex_b5.Thm_Tile_Construction_Family_OwnedFamF_FTrv_trv_routePiece_stem
-- name    : Tile.Construction.Family.OwnedFamF.FTrv.trv_routePiece_stem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:19:11.003088+00:00
-- url     : https://prove2.me/theorems/a1b5432e-9474-50e0-a893-09268442729d
-- title:
--   Lemma trv_routePiece_stem (Family.OwnedFamFTrv)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamF.FTrv.trv_routePiece_stem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamFTrv`). Source docstring: Every placed tile of a TRAVEL keyed return route has only stemmed labels. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFTrv.lean#L1101

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

section Shared

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by sorry

end TRVRoute

end FTrv

end OwnedFamF

end Family

end Construction

end Tile
