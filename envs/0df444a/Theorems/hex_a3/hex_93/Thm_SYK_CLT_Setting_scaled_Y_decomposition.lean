-- Prove2me | Theorems.hex_a3.hex_93.Thm_SYK_CLT_Setting_scaled_Y_decomposition
-- name    : SYK.CLT.Setting.scaled_Y_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:05.413+00:00
-- url     : https://prove2.me/theorems/a393db77-75ec-58a1-ab02-7a91a6d9a7ec
-- title:
--   Setting: scaled Y decomposition
-- statement:
--   Exact finite-size fluctuation decomposition in Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L94-L106
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L94-L106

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

theorem SYK.CLT.Setting.scaled_Y_decomposition {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    S.fluctuationScale n •
      (S.YGaussianLp β n -
        Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ)) =
      (S.fluctuationScale n *
        (β * deriv (fun b => Real.log (S.meanZ b n)) β /
          Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) •
        quadraticGaussianLp (InteractionIndex (S.N n) q) +
      S.fluctuationScale n • S.higherChaosRemainderLp β n := by sorry
