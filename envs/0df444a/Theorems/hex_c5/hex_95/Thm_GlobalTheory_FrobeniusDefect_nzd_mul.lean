-- Prove2me | Theorems.hex_c5.hex_95.Thm_GlobalTheory_FrobeniusDefect_nzd_mul
-- name    : GlobalTheory.FrobeniusDefect.nzd_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:24.426844+00:00
-- url     : https://prove2.me/theorems/c5954370-d7c3-421a-a9fc-de11507b70ff
-- title:
--   Frobenius Defect: nzd mul
-- statement:
--   The Frobenius Defect construction uses the nzd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L9-L11

import Mathlib
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEquationOfTwistedCocycleDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusDefect
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.FrobeniusDefect.nzd_mul {a b : R} (ha : ∀ x : R, a * x = 0 → x = 0) (hb : ∀ x : R, b * x = 0 → x = 0) :
    ∀ x : R, (a * b) * x = 0 → x = 0 := by sorry
