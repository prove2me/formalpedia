-- Prove2me | Theorems.hex_80.hex_1e.Thm_V7_Stage7StrictRandomizedExpected_strictHardInstance_normalized
-- name    : V7.Stage7StrictRandomizedExpected.strictHardInstance_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:19.861487+00:00
-- url     : https://prove2.me/theorems/801edc9a-2bc1-4a18-8bff-e9c2a4f92fd7
-- title:
--   Stage7 Strict Randomized Expected: strict Hard Instance normalized
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the strict Hard Instance normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L194-L200
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L194-L200

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.strictHardInstance_normalized {eps H : ℝ} {x0 : StrictPoint}
    (heps : 0 < eps) (hH : 0 < H) :
    StrictNormalizedInstance eps x0 ((2 * eps) / H) (2 * H)
      (hardOracle eps x0 H) (hardMinimizer x0 H) := by sorry
