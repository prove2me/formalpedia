-- Prove2me | Theorems.hex_9c.hex_e0.Thm_SYK_GaussianChaos_multiIndexList_length
-- name    : SYK.GaussianChaos.multiIndexList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:51.769025+00:00
-- url     : https://prove2.me/theorems/9ce09ebf-76a9-555c-a519-bca4fc0d4f83
-- title:
--   Gaussian Chaos: multi Index List length
-- statement:
--   The iteration length is the total order of the multi-index.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L407-L410
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L407-L410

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

theorem SYK.GaussianChaos.multiIndexList_length (α : ι → ℕ) :
    (multiIndexList α).length = ∑ i, α i := by sorry
