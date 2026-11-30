-- Prove2me | Theorems.hex_bb.hex_5d.Thm_SYK_GaussianChaos_contDiff_partialList
-- name    : SYK.GaussianChaos.contDiff_partialList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:34.295312+00:00
-- url     : https://prove2.me/theorems/bb5d9418-0bf3-5f35-99fe-1d56d0b2387c
-- title:
--   Gaussian Chaos: cont Diff partial List
-- statement:
--   Iterating a prescribed list of coordinate derivatives consumes exactly
--   the length of that list from the differentiability order.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L246-L257
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L246-L257

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.contDiff_partialList (l : List ι) (n : ℕ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (l.length + n) f) :
    ContDiff ℝ n (partialList l f) := by sorry
