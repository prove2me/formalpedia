-- Prove2me | Theorems.hex_56.hex_6e.Thm_GlobalTheory_DiscEval_two_mul_div_le
-- name    : GlobalTheory.DiscEval.two_mul_div_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:53:38.778666+00:00
-- url     : https://prove2.me/theorems/566e73ea-3c57-4960-b05b-652894dfdedc
-- title:
--   Disc Eval: two mul div le
-- statement:
--   The Disc Eval construction uses the two mul div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L102-L104

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.two_mul_div_le (k M : ℕ) : k / (M * 2) + k / (M * 2) ≤ k / M := by sorry
