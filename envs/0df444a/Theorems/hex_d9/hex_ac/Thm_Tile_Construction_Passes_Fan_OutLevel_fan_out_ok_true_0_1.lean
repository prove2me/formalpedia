-- Prove2me | Theorems.hex_d9.hex_ac.Thm_Tile_Construction_Passes_Fan_OutLevel_fan_out_ok_true_0_1
-- name    : Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_true_0_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:45:57.816885+00:00
-- url     : https://prove2.me/theorems/d9ac5040-bdcb-578d-a083-8a90d55db46b
-- title:
--   Lemma fan_out_ok_true_0_1 (Passes.Fan.OutLevel)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.OutLevel.fan_out_ok_true_0_1` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.OutLevel`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutLevel.lean#L313

import Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
import Definitions.hex_a4.hex_40.Def_Tile_Construction_Passes_Fan_OutLevel
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Passes.Fan.OutLevel

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Fan.Level (fanLevel)

open Tile.Construction.Passes.Cbp.Level (cbpLevel cbpGeom)

theorem fan_out_ok_true_0_1 :
    pairOK (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by sorry

end OutLevel

end Fan

end Passes

end Construction

end Tile
