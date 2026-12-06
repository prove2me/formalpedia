-- Prove2me | Theorems.hex_aa.hex_6d.Thm_Tile_Construction_Take_Classification_takeClassification
-- name    : Tile.Construction.Take.Classification.takeClassification
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:32:11.727344+00:00
-- url     : https://prove2.me/theorems/aa6d357b-c2cd-4009-a57d-3fc5bd918e35
-- title:
--   Lemma takeClassification (Take.Classification)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Classification.takeClassification` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Classification`). Source docstring: **(C) TAKE classification**, the exact statement consumed by first-decode legality. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Classification.lean#L260

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem takeClassification : Tile.Construction.Invariant.FirstDecodeLocal.TakeClassification code
    hcode hseed := by sorry

end Classification

end Take

end Construction

end Tile
