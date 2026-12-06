-- Prove2me | Theorems.hex_56.hex_84.Thm_Tile_Construction_Passes_Cbp_TakeExclusion_nsTile_keyed
-- name    : Tile.Construction.Passes.Cbp.TakeExclusion.nsTile_keyed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:45:47.229796+00:00
-- url     : https://prove2.me/theorems/5684911d-cf5a-5fb2-b010-9bbeda7ba89e
-- title:
--   Lemma nsTile_keyed (Passes.Cbp.TakeExclusion)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.TakeExclusion.nsTile_keyed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.TakeExclusion`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/TakeExclusion.lean#L68

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)

open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead

theorem nsTile_keyed (side : Fin 4) (odd : Bool) (key :
    Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) := by sorry

end TakeExclusion

end Cbp

end Passes

end Construction

end Tile
