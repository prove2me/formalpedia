-- Prove2me | Theorems.hex_9b.hex_50.Thm_Tile_Construction_Passes_Cbp_ClosureCheck_takeFree_out
-- name    : Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_out
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:57:19.275547+00:00
-- url     : https://prove2.me/theorems/9b50d14e-b5c0-46d4-ad88-07d4446e00ba
-- title:
--   Lemma takeFree_out (Passes.Cbp.ClosureCheck)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_out` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.ClosureCheck`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/ClosureCheck.lean#L232

import Definitions.hex_b3.hex_54.Def_Tile_Construction_Passes_Cbp_ClosureCheck
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

theorem takeFree_out (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 1 = true := by sorry

end ClosureCheck

end Cbp

end Passes

end Construction

end Tile
