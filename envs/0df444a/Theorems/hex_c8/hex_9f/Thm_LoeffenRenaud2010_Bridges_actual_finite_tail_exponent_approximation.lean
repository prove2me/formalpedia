-- Prove2me | Theorems.hex_c8.hex_9f.Thm_LoeffenRenaud2010_Bridges_actual_finite_tail_exponent_approximation
-- name    : LoeffenRenaud2010.Bridges.actual_finite_tail_exponent_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:01:41.337506+00:00
-- url     : https://prove2.me/theorems/c89f5fbe-4589-5967-a243-de8d28c45fc2
-- title:
--   Finite shifted tails and exponential jumps approximate the original Lévy exponent
-- statement:
--   Shift the negative jump tail toward zero and approximate the Gaussian term by compensated exponential jumps, obtaining the actual pointwise Laplace exponent limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

open Set MeasureTheory Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_finite_tail_exponent_approximation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    let r := fun n : ℕ => (n : ℝ)+1
    let δ := fun n => (r n)⁻¹
    let z := fun n (y : ℝ) => min (y+δ n) 0
    let η := fun n => (X.ν.restrict (Iio (-(δ n)))).map (fun y => y+δ n)
    let w := fun n => X.σ^2*(r n)^2/2
    let T := fun n (x : ℝ) => LoeffenRenaud2010.jumpTail (η n) x + w n*Real.exp (-(r n)*x)
    let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
    let d := fun n => X.c-(∫ y in Iio (0 : ℝ), z n y*c y ∂X.ν) + w n/r n
    ∀ θ > 0, Tendsto (fun n => θ*(d n-(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*T n y)))
      atTop (𝓝 (X.ψ θ)) := by
  sorry
