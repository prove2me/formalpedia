-- Prove2me | Theorems.hex_d9.hex_2d.Thm_SYK_CLT_Setting_relativeFluctuation_pi_clt
-- name    : SYK.CLT.Setting.relativeFluctuation_pi_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:47.674145+00:00
-- url     : https://prove2.me/theorems/d92d7b5c-ff1a-565b-b0a9-521d12cf8199
-- title:
--   Setting: relative Fluctuation pi clt
-- statement:
--   The Setting construction uses the relative Fluctuation pi clt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/RelativeCLT.lean#L79-L130
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/RelativeCLT.lean#L79-L130

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.relativeFluctuation_pi_clt {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution
        (fun n (g : InteractionIndex (S.N n) q → ℝ) =>
          S.relativeFluctuation β n (WithLp.toLp 2 g))
        atTop
        (fun x : ℝ =>
          (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
        (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
        (gaussianReal 0 1) := by sorry
