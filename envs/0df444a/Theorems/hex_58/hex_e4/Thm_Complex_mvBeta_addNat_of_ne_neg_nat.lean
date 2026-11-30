-- Prove2me | Theorems.hex_58.hex_e4.Thm_Complex_mvBeta_addNat_of_ne_neg_nat
-- name    : Complex.mvBeta_addNat_of_ne_neg_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:56.973907+00:00
-- url     : https://prove2.me/theorems/58e46c11-12f9-56fd-bfb4-af602fe15be4
-- title:
--   Complex: mv Beta add Nat of ne neg nat
-- statement:
--   Positive integer translates of `mvBeta`, assuming only that the coordinate parameters avoid
--   the poles of the Gamma function. This hypothesis is substantially weaker than
--   membership in `mvBetaConvergent`.
--
--   Some pole-avoidance hypothesis is necessary: because Mathlib totalizes `Gamma` to be zero at its
--   poles, the displayed identity is not valid for arbitrary complex parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L94-L131
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L94-L131

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.mvBeta_addNat_of_ne_neg_nat {b : ι → ℂ}
    (hb : ∀ i (k : ℕ), b i ≠ -(k : ℂ))
    (m : ι → ℕ) :
    mvBeta (fun i : ι => b i + (m i : ℂ)) * (ascPochhammer ℂ (∑ i, m i)).eval (∑ i, b i) =
    mvBeta b * ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by sorry
