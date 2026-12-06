-- Prove2me | Theorems.hex_c8.hex_8b.Thm_Tile_Construction_Orientation_CertSelNativeProved_H2
-- name    : Tile.Construction.Orientation.CertSelNativeProved.H2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:49:17.249082+00:00
-- url     : https://prove2.me/theorems/c88b9d34-796c-5e49-a068-0566c04ff202
-- title:
--   Lemma H2 (Orientation.CertSelNativeProved)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.CertSelNativeProved.H2` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.CertSelNativeProved`). Source docstring: **`H2`**: no elbowed odd stock label spells a checked label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/CertSelNativeProved.lean#L451

import Definitions.hex_48.hex_5e.Def_Tile_Construction_Select_CertSel
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Fibres (StockLabel)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.CertSel (CertSel)

section Checks

end Checks

section Checked

end Checked

section H023

theorem H2 (k : Fin 4) : ∀ l, CL (tab k) l → ∀ s ∈ (oddD k).elbow.stock, ∀ d l',
    s d = some l' → spell k (true, l') ≠ spell k (false, l) := by sorry

end H023

end CertSelNativeProved

end Orientation

end Construction

end Tile
