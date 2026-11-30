-- Prove2me | Theorems.hex_d5.hex_e7.Thm_SYK_GaussianChaos_continuous_hermiteMulti
-- name    : SYK.GaussianChaos.continuous_hermiteMulti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:03.69579+00:00
-- url     : https://prove2.me/theorems/d5e71d0e-6890-59b1-acc9-c5a44d155343
-- title:
--   Gaussian Chaos: continuous hermite Multi
-- statement:
--   The multi-index Hermite product is continuous.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L575-L578
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L575-L578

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
omit [DecidableEq ι]

theorem SYK.GaussianChaos.continuous_hermiteMulti (α : ι → ℕ) : Continuous (hermiteMulti α) := by sorry
