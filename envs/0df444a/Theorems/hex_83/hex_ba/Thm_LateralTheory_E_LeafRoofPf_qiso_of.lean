-- Prove2me | Theorems.hex_83.hex_ba.Thm_LateralTheory_E_LeafRoofPf_qiso_of
-- name    : LateralTheory.E.LeafRoofPf.qiso_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:43.114142+00:00
-- url     : https://prove2.me/theorems/83ba40dd-bf37-56c7-acae-e1026fb451cb
-- title:
--   Leaf Roof Pf: qiso of
-- statement:
--   The Leaf Roof Pf construction uses the qiso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofPf.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofPf.lean#L8-L28

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofPf

theorem LateralTheory.E.LeafRoofPf.qiso_of {B W D : Type} [CommRing B] [CommRing W] [CommRing D] (α : B →+* W) (I : Ideal B) (h : W →+* D)
    (hI : ∀ x, h (α x) = 0 ↔ x ∈ I) (hs : ∀ w, ∃ x, h w = h (α x)) (hk : ∀ w, h w = 0 → w ∈ I.map α) :
    QIso α I := by sorry
