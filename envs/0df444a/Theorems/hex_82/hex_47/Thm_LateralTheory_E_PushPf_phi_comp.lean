-- Prove2me | Theorems.hex_82.hex_47.Thm_LateralTheory_E_PushPf_phi_comp
-- name    : LateralTheory.E.PushPf.phi_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:49.165901+00:00
-- url     : https://prove2.me/theorems/8247d3db-47f8-5c31-86c7-9f5acb72d06f
-- title:
--   Push Pf: phi comp
-- statement:
--   The Push Pf construction uses the phi comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L14-L14

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut
variable {C D : Type} [CommRing C] [CommRing D] (v : C →+* D) (Q : Ideal D) [Q.IsPrime]

theorem LateralTheory.E.PushPf.phi_comp : (phi v Q).range.subtype.comp (phi v Q).rangeRestrict = phi v Q := by sorry
