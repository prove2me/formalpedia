-- Prove2me | Theorems.hex_5f.hex_92.Thm_Kyprianou_Ch08_StageB_tilted_Z_right_secant_ratio_limit
-- name    : Kyprianou.Ch08.StageB.tilted_Z_right_secant_ratio_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:39:40.001738+00:00
-- url     : https://prove2.me/theorems/5f928a75-014b-529d-bdd7-94b00c380fa0
-- title:
--   Right secants of the generalized Z-scale and ordinary scale
-- statement:
--   At any positive cap with nonzero right derivative of the ordinary scale, the right secant ratio of the generalized Z-scale to the ordinary scale converges to the ratio of their right derivatives, and the secant denominator is eventually nonzero. The generalized derivative is the exponentially scaled tilted Stieltjes regulator coefficient.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch08
open scoped Topology

theorem Kyprianou.Ch08.StageB.tilted_Z_right_secant_ratio_limit (W : ℝ → ℝ) (a θ p : ℝ) (ha : 0 < a)
    (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hder : derivWithin W (Ici a) a ≠ 0) :
    let V := tiltedScale θ W
    let Z := Zscale p V
    let G := fun y : ℝ => Real.exp (θ * y) * Z y
    Tendsto (fun b => (G b - G a) / (W b - W a)) (𝓝[>] a)
      (𝓝 (Real.exp (θ * a) * (p * V a + θ * Z a) / derivWithin W (Ici a) a)) ∧
      ∀ᶠ b in 𝓝[>] a, W b - W a ≠ 0 := by sorry
