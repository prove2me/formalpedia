-- Prove2me | Theorems.hex_a1.hex_25.Thm_Tile_Construction_Family_OwnedSplit_fine_split
-- name    : Tile.Construction.Family.OwnedSplit.fine_split
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:48:53.694151+00:00
-- url     : https://prove2.me/theorems/a125f03f-9b37-597a-bf7a-2b2a81862617
-- title:
--   Lemma fine_split (Family.OwnedSplit)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedSplit.fine_split` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedSplit`). Source docstring: **The fine odd labels**: the launch port, the reader port `ln o head 0`, or a spelling under `Hrest`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSplit.lean#L245

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
import Definitions.hex_b0.hex_69.Def_Tile_Construction_Family_OwnedStation
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedStation

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem fine_split (l : Label) (h : FineL l) :
    (∃ n, l = .north (.lo true .head n)) ∨ l = .north (.ln true .head 0) ∨
      HeadIn Hrest (labelSpell l) := by sorry

end OwnedSplit

end Family

end Construction

end Tile
