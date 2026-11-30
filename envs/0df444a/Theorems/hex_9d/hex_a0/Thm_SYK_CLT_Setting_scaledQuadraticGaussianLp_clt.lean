-- Prove2me | Theorems.hex_9d.hex_a0.Thm_SYK_CLT_Setting_scaledQuadraticGaussianLp_clt
-- name    : SYK.CLT.Setting.scaledQuadraticGaussianLp_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:46.863405+00:00
-- url     : https://prove2.me/theorems/9da0b26e-ba26-5148-8536-2cfe984c4564
-- title:
--   Setting: scaled Quadratic Gaussian Lp clt
-- statement:
--   The leading scaled chaos has the conditional Gaussian limit on the
--   product coupling space at nonzero inverse temperature. The coefficient
--   calculation itself remains valid at zero inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L156-L179
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L156-L179

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.scaledQuadraticGaussianLp_clt {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) (_hβ : β ≠ 0) :
    TendstoInDistribution
      (fun n (g : InteractionIndex (S.N n) q → ℝ) =>
        (S.fluctuationScale n *
          (β * deriv (fun b => Real.log (S.meanZ b n)) β /
            Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) *
          (quadraticGaussianLp (InteractionIndex (S.N n) q) g))
      atTop
      (fun x : ℝ =>
        (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
      (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
      (gaussianReal 0 1) := by sorry
