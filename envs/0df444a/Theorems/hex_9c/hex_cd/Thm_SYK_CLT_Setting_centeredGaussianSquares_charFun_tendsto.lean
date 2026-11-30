-- Prove2me | Theorems.hex_9c.hex_cd.Thm_SYK_CLT_Setting_centeredGaussianSquares_charFun_tendsto
-- name    : SYK.CLT.Setting.centeredGaussianSquares_charFun_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:16.317219+00:00
-- url     : https://prove2.me/theorems/9ccdfc55-b5d9-501d-b018-248b7860fbcb
-- title:
--   Setting: centered Gaussian Squares char Fun tendsto
-- statement:
--   The normalized sum of independent Gaussian squares has the standard
--   Gaussian characteristic-function limit.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticCLT.lean#L65-L76
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticCLT.lean#L65-L76

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
open SYK SYK.CLT
variable {q : ℕ} (S : Setting q)

theorem SYK.CLT.Setting.centeredGaussianSquares_charFun_tendsto (t : ℝ) :
    Tendsto (fun n => charFun
      ((gaussianCouplings (InteractionIndex (S.N n) q)).map (fun g =>
        (Real.sqrt (Fintype.card (InteractionIndex (S.N n) q) : ℝ))⁻¹ *
          ∑ i : InteractionIndex (S.N n) q, centeredGaussianSquare (g i))) t) atTop
      (𝓝 (charFun (gaussianReal 0 1) t)) := by sorry
