-- Prove2me | Theorems.hex_96.hex_7f.Thm_UpperTheory_eq_zero_of_orthogonal_even_homogeneous_trig
-- name    : UpperTheory.eq_zero_of_orthogonal_even_homogeneous_trig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:52.625885+00:00
-- url     : https://prove2.me/theorems/967fd541-acb8-5944-a3fc-c2bdc976ceba
-- title:
--   Upper Theory: eq zero of orthogonal even homogeneous trig
-- statement:
--   The Upper Theory construction uses the eq zero of orthogonal even homogeneous trig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EqZeroOfOrthogonalEvenHomogeneousTrig.lean#L32-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EqZeroOfOrthogonalEvenHomogeneousTrig.lean#L32-L103

import Mathlib
import Definitions.hex_62.hex_97.Def_Development_AutomorphicArithmetic_WhittakerHecke_EqZeroOfOrthogonalEvenHomogeneousTrig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory

theorem UpperTheory.eq_zero_of_orthogonal_even_homogeneous_trig :
    ∀ (F : ℝ → ℂ), Continuous F → (∀ t, F (t + Real.pi) = F t) →
        (∀ (e : ℕ) (p : MvPolynomial (Fin 2) ℂ), p.IsHomogeneous (2 * e) →
          ∫ t in (0 : ℝ)..2 * Real.pi, MvPolynomial.eval ![(Real.sin t : ℂ), (Real.cos t : ℂ)] p * F t = 0) →
        ∀ t, F t = 0 := by sorry
