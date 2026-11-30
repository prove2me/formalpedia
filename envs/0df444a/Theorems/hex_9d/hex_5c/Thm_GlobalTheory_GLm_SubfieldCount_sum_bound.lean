-- Prove2me | Theorems.hex_9d.hex_5c.Thm_GlobalTheory_GLm_SubfieldCount_sum_bound
-- name    : GlobalTheory.GLm.SubfieldCount.sum_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:49:41.643393+00:00
-- url     : https://prove2.me/theorems/9d5ce98f-dbbc-5a8c-9e96-27b28d575757
-- title:
--   Subfield Count: sum bound
-- statement:
--   The Subfield Count construction uses the sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L8-L17

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.SubfieldCount

theorem GlobalTheory.GLm.SubfieldCount.sum_bound {g : ℕ} (hg : 5 ≤ g) (m : ℕ) :
    4 * (∑ e ∈ Finset.range m, (g ^ (e + 1) - 1)) + 4 * m + 5 ≤ 5 * g ^ m := by sorry
