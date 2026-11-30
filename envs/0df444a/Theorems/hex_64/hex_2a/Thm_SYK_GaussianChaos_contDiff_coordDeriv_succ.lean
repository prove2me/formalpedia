-- Prove2me | Theorems.hex_64.hex_2a.Thm_SYK_GaussianChaos_contDiff_coordDeriv_succ
-- name    : SYK.GaussianChaos.contDiff_coordDeriv_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:17.4942+00:00
-- url     : https://prove2.me/theorems/642ada59-634a-50fe-808b-978702e5b591
-- title:
--   Gaussian Chaos: cont Diff coord Deriv succ
-- statement:
--   One coordinate derivative reduces a finite differentiability order by
--   one.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L234-L242
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L234-L242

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

theorem SYK.GaussianChaos.contDiff_coordDeriv_succ (i : ι) (n : ℕ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (coordDeriv i f) := by sorry
