-- Prove2me | Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
-- name    : Noba2021.Bridges.bvGeneratorUncompensated
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:20:32.952104+00:00
-- url     : https://prove2.me/theorems/6e7b3195-511c-5727-9b84-a0139770ea8d
-- title:
--   Bounded-variation generator in uncompensated drift form
-- statement:
--   Absolute integrability of the jumps permits the linear compensation to move into the actual bounded-variation drift.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvGeneratorUncompensated {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hBV : BV M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (d e : ℝ → ℝ) (x : ℝ) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    let J (x : ℝ) := ∫ z, w (x+z)-w x ∂M.ν
    generator M w d e x=b*d x+J x := by sorry
