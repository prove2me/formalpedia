-- Prove2me | Theorems.hex_53.hex_29.Thm_Tile_Construction_Take_Classification_receiver_excl
-- name    : Tile.Construction.Take.Classification.receiver_excl
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:12:43.24902+00:00
-- url     : https://prove2.me/theorems/5329b4b0-9aad-53ef-a898-6a1e50939d89
-- title:
--   Lemma receiver_excl (Take.Classification)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Classification.receiver_excl` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Classification`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Classification.lean#L67

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_d8.hex_08.Def_Tile_Construction_Take_Classification
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem receiver_excl {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context) : Excl role.move.2 := by sorry

end Classification

end Take

end Construction

end Tile
