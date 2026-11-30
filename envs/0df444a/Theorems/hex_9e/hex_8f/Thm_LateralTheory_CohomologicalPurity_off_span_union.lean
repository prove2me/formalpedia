-- Prove2me | Theorems.hex_9e.hex_8f.Thm_LateralTheory_CohomologicalPurity_off_span_union
-- name    : LateralTheory.CohomologicalPurity.off_span_union
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:44.376706+00:00
-- url     : https://prove2.me/theorems/9e8f0c6f-aead-5f34-876a-7766d57ad5c5
-- title:
--   Cohomological Purity: off span union
-- statement:
--   The Cohomological Purity construction uses the off span union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafOffContPf.lean#L55-L62

import Definitions.hex_c6.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsContPf
import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.off_span_union (A : Type) [CommRing A] (u v : Set A) :
    off A (Ideal.span (u ∪ v)) = off A (Ideal.span u) ⊔ off A (Ideal.span v) := by sorry
