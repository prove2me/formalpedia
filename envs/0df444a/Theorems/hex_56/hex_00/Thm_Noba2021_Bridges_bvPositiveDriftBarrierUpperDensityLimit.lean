-- Prove2me | Theorems.hex_56.hex_00.Thm_Noba2021_Bridges_bvPositiveDriftBarrierUpperDensityLimit
-- name    : Noba2021.Bridges.bvPositiveDriftBarrierUpperDensityLimit
-- status  : Open
-- author  : @WillR
-- created : 2026-12-09T21:13:01.893897+00:00
-- url     : https://prove2.me/theorems/5600561c-00c6-5b19-be9b-cc8099aaeb30
-- title:
--   For positive BV drift the upper interior density tends to one
-- statement:
--   Compare secants derived from the interior generator equation and the true upward-regular exit primitive.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvPositiveDriftBarrierUpperDensityLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β : ℝ) (ha : 0<a) (hq : 0<q) (d e : ℝ → ℝ) (L : ℝ≥0)
    (hw : LipschitzWith L (v M q β a)) (hC : Cline1 (v M q β a) d)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M (v M q β a) d e x-q*v M q β a x=0)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)) :
    Tendsto d (𝓝[<] a) (𝓝 1) := by sorry
