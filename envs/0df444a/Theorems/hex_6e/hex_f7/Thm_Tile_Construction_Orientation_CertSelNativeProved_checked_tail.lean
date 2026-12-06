-- Prove2me | Theorems.hex_6e.hex_f7.Thm_Tile_Construction_Orientation_CertSelNativeProved_checked_tail
-- name    : Tile.Construction.Orientation.CertSelNativeProved.checked_tail
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:17:52.039597+00:00
-- url     : https://prove2.me/theorems/6ef73ddb-c3b0-5a4d-916c-a975f3311f74
-- title:
--   Lemma checked_tail (Orientation.CertSelNativeProved)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.CertSelNativeProved.checked_tail` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.CertSelNativeProved`). Source docstring: **Master string lemma**: a checked label that spells (framed) as a foreign BF port is the reader-start label `(4, [1])`, and the port is the FAN reader-start tail. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/CertSelNativeProved.lean#L733

import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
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

end H023

section H1

end H1

section Strings

theorem checked_tail (k : Fin 4) (l : Label) (hl : CL (tab k) l) (j d k' : Fin 4) (T : String)
    (hT : T ∈ bfTails)
    (h : Tile.Construction.Frames.Frozen.label j (spell k (false, l)) =
      "c43-r1-BF" ++ toString d.val ++ T ++ Tile.Construction.Frames.Frozen.suffix k') :
    l = (4, [1]) ∧ T = lnE := by sorry

end Strings

end CertSelNativeProved

end Orientation

end Construction

end Tile
