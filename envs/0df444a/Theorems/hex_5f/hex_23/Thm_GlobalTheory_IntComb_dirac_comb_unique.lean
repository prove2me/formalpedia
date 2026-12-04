-- Prove2me | Theorems.hex_5f.hex_23.Thm_GlobalTheory_IntComb_dirac_comb_unique
-- name    : GlobalTheory.IntComb.dirac_comb_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:41.830856+00:00
-- url     : https://prove2.me/theorems/5f234152-5723-5749-b9e4-b813094171d0
-- title:
--   Int Comb: dirac comb unique
-- statement:
--   The Int Comb construction uses the dirac comb unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L51-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L51-L84

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb

theorem GlobalTheory.IntComb.dirac_comb_unique : ∀ (n : ℕ) (T : SchwartzMap (Fin n → ℝ) ℂ →L[ℂ] ℂ),
    (∀ k : Fin n → ℤ, ∀ f f' : SchwartzMap (Fin n → ℝ) ℂ, (∀ x, f' x = f (x + fun i => (k i : ℝ))) → T f' = T f) →
    (∀ m : Fin n → ℤ, ∀ f f' : SchwartzMap (Fin n → ℝ) ℂ,
      (∀ x, f' x = Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * x i : ℝ) : ℂ)) * f x) → T f' = T f) →
    ∃ c : ℂ, ∀ f : SchwartzMap (Fin n → ℝ) ℂ, T f = c * ∑' k : Fin n → ℤ, f (fun i => (k i : ℝ)) := by sorry
