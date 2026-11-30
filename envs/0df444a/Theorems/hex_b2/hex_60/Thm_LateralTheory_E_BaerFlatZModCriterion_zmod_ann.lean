-- Prove2me | Theorems.hex_b2.hex_60.Thm_LateralTheory_E_BaerFlatZModCriterion_zmod_ann
-- name    : LateralTheory.E.BaerFlatZModCriterion.zmod_ann
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:49:35.460158+00:00
-- url     : https://prove2.me/theorems/b26079fb-94ba-5387-8ecb-33c31910e38f
-- title:
--   Baer Flat ZMod Criterion: zmod ann
-- statement:
--   The Baer Flat ZMod Criterion construction uses the zmod ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaerFlatZModCriterion.lean#L72-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaerFlatZModCriterion.lean#L72-L102

import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
import Definitions.hex_c3.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_BaerFlatZModCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.BaerFlatZModCriterion
open TensorProduct

theorem LateralTheory.E.BaerFlatZModCriterion.zmod_ann (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ b : ZMod q, a * b = 0 ∧ ∀ r : ZMod q, b * r = 0 → ∃ s, r = a * s := by sorry
