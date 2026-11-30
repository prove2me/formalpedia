-- Prove2me | Theorems.hex_a7.hex_d1.Thm_SYK_GaussianChaos_partialList_perm
-- name    : SYK.GaussianChaos.partialList_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:51.556946+00:00
-- url     : https://prove2.me/theorems/a7d104cc-1860-5987-a303-519c64904e02
-- title:
--   Gaussian Chaos: partial List perm
-- statement:
--   Reordering partial derivatives needs only as many derivatives as the list length.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L650-L662
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L650-L662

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

theorem SYK.GaussianChaos.partialList_perm {l k : List ι} (hp : l.Perm k)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ l.length f) :
    partialList l f = partialList k f := by sorry
