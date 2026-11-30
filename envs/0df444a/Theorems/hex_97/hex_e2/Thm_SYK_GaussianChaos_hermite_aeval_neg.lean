-- Prove2me | Theorems.hex_97.hex_e2.Thm_SYK_GaussianChaos_hermite_aeval_neg
-- name    : SYK.GaussianChaos.hermite_aeval_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:13.446717+00:00
-- url     : https://prove2.me/theorems/97e2a83a-6c1a-5e4f-9e6e-03b3af74284a
-- title:
--   Gaussian Chaos: hermite aeval neg
-- statement:
--   The Gaussian Chaos construction uses the hermite aeval neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L44-L65
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L44-L65

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hermite_aeval_neg (n : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite n) =
      (-1) ^ n * Polynomial.aeval x (Polynomial.hermite n) := by sorry
