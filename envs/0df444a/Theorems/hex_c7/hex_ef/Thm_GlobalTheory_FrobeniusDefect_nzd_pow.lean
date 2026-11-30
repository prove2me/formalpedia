-- Prove2me | Theorems.hex_c7.hex_ef.Thm_GlobalTheory_FrobeniusDefect_nzd_pow
-- name    : GlobalTheory.FrobeniusDefect.nzd_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:52:43.338728+00:00
-- url     : https://prove2.me/theorems/c7eff2a5-0cec-475c-8598-7dc441a029c5
-- title:
--   Frobenius Defect: nzd pow
-- statement:
--   The Frobenius Defect construction uses the nzd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusEquationOfTwistedCocycleDefect.lean#L13-L16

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

theorem GlobalTheory.FrobeniusDefect.nzd_pow {a : R} (ha : ∀ x : R, a * x = 0 → x = 0) :
    ∀ n : ℕ, ∀ x : R, a ^ n * x = 0 → x = 0
  := by sorry
