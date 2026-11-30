-- Prove2me | Theorems.hex_b1.hex_55.Thm_GlobalTheory_GLm_inPat_phI_last_iff
-- name    : GlobalTheory.GLm.inPat_phI_last_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:52:41.991809+00:00
-- url     : https://prove2.me/theorems/b1557d08-6521-5063-89d2-664774bee217
-- title:
--   GLm: in Pat ph I last iff
-- statement:
--   The GLm construction uses the in Pat ph I last iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumGraphEqSumEntN.lean#L59-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumGraphEqSumEntN.lean#L59-L108

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_10.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumGraphEqSumEntN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.inPat_phI_last_iff {N : ℕ} (k s : ℕ) (M : Mt g N) :
    InPat (phI k s s) M ↔ IsUniUp M ∧ ∀ a, s ≤ a → a < s + k → entN M a (s + k) = 0 := by sorry
