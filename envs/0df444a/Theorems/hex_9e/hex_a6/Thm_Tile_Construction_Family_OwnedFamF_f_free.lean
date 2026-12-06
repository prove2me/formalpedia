-- Prove2me | Theorems.hex_9e.hex_a6.Thm_Tile_Construction_Family_OwnedFamF_f_free
-- name    : Tile.Construction.Family.OwnedFamF.f_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:42.258585+00:00
-- url     : https://prove2.me/theorems/9ea6a174-d048-588d-9cb5-a7e052caed3d
-- title:
--   Lemma f_free (Family.OwnedFamF)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamF.f_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamF`). Source docstring: **The v7g family `.f j` is free of the odd Q6SER heads `ln0H :: Hrest`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamF.lean#L70

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

theorem f_free (j : Fin 4) :
    Tile.Construction.Family.OwnedCore.Free (Tile.Construction.Family.OwnedCore.HeadIn
        (Tile.Construction.Family.OwnedSplit.ln0H :: Tile.Construction.Family.OwnedSplit.Hrest))
      (Tile.Construction.Family.OwnedCore.Inv.family (.f j)) := by sorry

end OwnedFamF

end Family

end Construction

end Tile
