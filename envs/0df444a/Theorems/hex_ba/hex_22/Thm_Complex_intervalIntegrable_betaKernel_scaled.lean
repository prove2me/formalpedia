-- Prove2me | Theorems.hex_ba.hex_22.Thm_Complex_intervalIntegrable_betaKernel_scaled
-- name    : Complex.intervalIntegrable_betaKernel_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:16.925259+00:00
-- url     : https://prove2.me/theorems/ba223f47-d6be-4acc-b79a-1614aa77d8be
-- title:
--   Complex: interval Integrable beta Kernel scaled
-- statement:
--   The scaled Beta kernel is interval-integrable on `[0, a]` under the usual convergence
--   conditions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L27-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L27-L74

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Complex

theorem Complex.intervalIntegrable_betaKernel_scaled {u v : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re) {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (u - 1) * ((a : ℂ) - x) ^ (v - 1)) volume 0 a := by sorry
