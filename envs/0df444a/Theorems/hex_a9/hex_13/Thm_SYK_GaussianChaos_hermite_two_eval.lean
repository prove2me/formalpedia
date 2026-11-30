-- Prove2me | Theorems.hex_a9.hex_13.Thm_SYK_GaussianChaos_hermite_two_eval
-- name    : SYK.GaussianChaos.hermite_two_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:59.493366+00:00
-- url     : https://prove2.me/theorems/a91388a4-5fad-5ee7-b6a4-98ab2b27ac2a
-- title:
--   Gaussian Chaos: hermite two eval
-- statement:
--   The degree-two probabilists' Hermite polynomial evaluated on the real line.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L25-L29
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L25-L29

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

theorem SYK.GaussianChaos.hermite_two_eval (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by sorry
