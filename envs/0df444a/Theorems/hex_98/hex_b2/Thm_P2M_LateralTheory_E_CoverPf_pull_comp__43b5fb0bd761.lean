-- Prove2me | Theorems.hex_98.hex_b2.Thm_P2M_LateralTheory_E_CoverPf_pull_comp__43b5fb0bd761
-- name    : P2M_LateralTheory_E_CoverPf_pull_comp__43b5fb0bd761
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:57:51.727327+00:00
-- url     : https://prove2.me/theorems/98b2777b-0bde-5845-8235-8415913b9f4e
-- title:
--   P2 M Lateral Theory E Cover Pf pull comp  43b5fb0bd761: P2 M Lateral Theory E Cover Pf pull comp  43b5fb0bd761
-- statement:
--   The P2 M Lateral Theory E Cover Pf pull comp  43b5fb0bd761 construction uses the P2 M Lateral Theory E Cover Pf pull comp  43b5fb0bd761 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverPf.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverPf.lean#L11-L15

import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
import Definitions.hex_8b.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_CoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.AcycQAPf
open LateralTheory LateralTheory.E LateralTheory.E.CoverPf

theorem P2M_LateralTheory_E_CoverPf_pull_comp__43b5fb0bd761 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) (q : ℕ) (m i : ℤ)
    (x : Ht q (sp A) m i) :
    pull _ (spMap (g.comp f)) _ _ x = pull _ (spMap g) _ _ (pull _ (spMap f) _ _ x) := by sorry

alias «LateralTheory».«E».«CoverPf».«pull_comp'» := P2M_LateralTheory_E_CoverPf_pull_comp__43b5fb0bd761
