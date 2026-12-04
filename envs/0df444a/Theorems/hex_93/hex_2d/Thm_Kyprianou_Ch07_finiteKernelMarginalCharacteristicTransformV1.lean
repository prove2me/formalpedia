-- Prove2me | Theorems.hex_93.hex_2d.Thm_Kyprianou_Ch07_finiteKernelMarginalCharacteristicTransformV1
-- name    : Kyprianou.Ch07.finiteKernelMarginalCharacteristicTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:49:35.422865+00:00
-- url     : https://prove2.me/theorems/932dc279-bc95-55e4-9de9-2e95f4a37867
-- title:
--   Characteristic transform of a finite nonnegative kernel marginal
-- statement:
--   A measurable nonnegative kernel on a product with finite total mass gives a finite measure with the integrated kernel as its density. Its characteristic transform equals the iterated integral of the kernel times the complex exponential.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.finiteKernelMarginalCharacteristicTransformV1 (M : Measure ℝ) [SFinite M]
    (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K)
    (hFin : (∫⁻ z, ∫⁻ x, K (z,x) ∂volume ∂M) < ⊤) :
    let G (x : ℝ) := ∫⁻ z, K (z,x) ∂M
    let Q := volume.withDensity G
    Q univ < ⊤ ∧
    ∀ θ : ℝ, charFun Q θ =
      ∫ z, ∫ x, (K (z,x)).toReal • Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) ∂volume ∂M := by sorry
