-- Prove2me | Theorems.hex_48.hex_d0.Thm_SYK_CLT_Setting_secondChaosScaledCoefficient_tendsto
-- name    : SYK.CLT.Setting.secondChaosScaledCoefficient_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:43.721932+00:00
-- url     : https://prove2.me/theorems/48d0d29b-8d04-5125-8263-612693e947b6
-- title:
--   Setting: second Chaos Scaled Coefficient tendsto
-- statement:
--   The scaled exact second-chaos coefficient has the manuscript limit.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaosAsymptotic.lean#L78-L101
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/SecondChaosAsymptotic.lean#L78-L101

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open Filter Asymptotics
open scoped Topology
open SYK SYK.CLT

theorem SYK.CLT.Setting.secondChaosScaledCoefficient_tendsto {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n => S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) atTop
      (𝓝 (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2))) := by sorry
