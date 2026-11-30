-- Prove2me | Theorems.hex_9e.hex_b0.Thm_LateralTheory_CohomologicalPurity_range_spec_quot
-- name    : LateralTheory.CohomologicalPurity.range_spec_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:50.047139+00:00
-- url     : https://prove2.me/theorems/9eb087f2-c8fe-578b-8ec5-fdd71fb2001b
-- title:
--   Cohomological Purity: range spec quot
-- statement:
--   The Cohomological Purity construction uses the range spec quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L66-L70

import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
import Definitions.hex_ef.hex_63.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdExcPf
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

theorem LateralTheory.CohomologicalPurity.range_spec_quot {A : Type} [CommRing A] (I : Ideal A) :
    (off A I : Set (Spec (CommRingCat.of A))) = (Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))ᶜ := by sorry
