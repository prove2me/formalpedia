-- Prove2me | Theorems.hex_98.hex_c5.Thm_Noba2021_Bridges_bvInteriorBoundaryGeneratorNonnegative
-- name    : Noba2021.Bridges.bvInteriorBoundaryGeneratorNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:32:48.607068+00:00
-- url     : https://prove2.me/theorems/98c57bae-82a8-5a21-81b2-a81940986b74
-- title:
--   Nonnegative bounded-variation generator at the candidate upper boundary
-- statement:
--   If the uncompensated drift is positive, upper regularity gives the matching left slope. If it is nonpositive, the left density bound itself gives the required boundary inequality.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvInteriorBoundaryGeneratorNonnegative {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (a q : ℝ) (ha : 0<a)
    (hC : Cline1 w d) (hd : ∀ x>0, 1≤d x) (hda : d a=1)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M w d e x-q*w x=0)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν) → Tendsto d (𝓝[<] a) (𝓝 1)) :
    0≤generator M w d e a-q*w a := by sorry
