-- Prove2me | Theorems.hex_98.hex_a9.Thm_SYK_GaussianChaos_hermiteList_multiIndexList
-- name    : SYK.GaussianChaos.hermiteList_multiIndexList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:26.800122+00:00
-- url     : https://prove2.me/theorems/98a96a96-1b98-59d2-b15e-b13ecccb3e9c
-- title:
--   Gaussian Chaos: hermite List multi Index List
-- statement:
--   Iterating the creation operators along `multiIndexList α` gives the product
--   `hermiteMulti α` of probabilists' Hermite polynomials.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L564-L571
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L564-L571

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

theorem SYK.GaussianChaos.hermiteList_multiIndexList (α : ι → ℕ) :
    hermiteList (multiIndexList α) = hermiteMulti α := by sorry
