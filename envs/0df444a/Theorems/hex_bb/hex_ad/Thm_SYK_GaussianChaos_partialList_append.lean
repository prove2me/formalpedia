-- Prove2me | Theorems.hex_bb.hex_ad.Thm_SYK_GaussianChaos_partialList_append
-- name    : SYK.GaussianChaos.partialList_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:01:39.160917+00:00
-- url     : https://prove2.me/theorems/bbadf7fe-5aa4-571b-8ce8-4536fed8ae09
-- title:
--   Gaussian Chaos: partial List append
-- statement:
--   Splitting an ordered list of partial derivatives at any prefix.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L190-L195
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L190-L195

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
omit [Fintype ι]

theorem SYK.GaussianChaos.partialList_append (l₁ l₂ : List ι) (f : (ι → ℝ) → ℝ) :
    partialList (l₁ ++ l₂) f = partialList l₂ (partialList l₁ f) := by sorry
