-- Prove2me | Theorems.hex_ae.hex_f5.Thm_SYK_CLT_Setting_normalizedQuadraticSum_clt
-- name    : SYK.CLT.Setting.normalizedQuadraticSum_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:23.21705+00:00
-- url     : https://prove2.me/theorems/aef50f83-df47-538e-ac35-b917320cd4b3
-- title:
--   Setting: normalized Quadratic Sum clt
-- statement:
--   The quadratic Gaussian sum converges to a standard normal law.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticCLT.lean#L79-L90
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticCLT.lean#L79-L90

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

theorem SYK.CLT.Setting.normalizedQuadraticSum_clt {q : ℕ} (S : Setting q) :
    TendstoInDistribution
      (fun n => normalizedQuadraticSum (S.N n) q) atTop (fun x : ℝ => x)
      (fun n => standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) := by sorry
