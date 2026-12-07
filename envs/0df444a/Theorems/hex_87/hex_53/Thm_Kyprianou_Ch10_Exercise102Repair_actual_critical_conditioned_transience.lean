-- Prove2me | Theorems.hex_87.hex_53.Thm_Kyprianou_Ch10_Exercise102Repair_actual_critical_conditioned_transience
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_critical_conditioned_transience
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:20:53.664028+00:00
-- url     : https://prove2.me/theorems/8753536d-e126-556a-b20b-1a34cd283710
-- title:
--   The actual critically conditioned Lévy process tends to infinity
-- statement:
--   The repaired mass theorem gives probability one, while the actual path is nonnegative. The conditioned occupation density gives an unbounded range, and the density return bound gives convergence to infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Exercise102Repair.actual_critical_conditioned_transience {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (hCritical : CriticalMechanism (Mechanism.psi T))
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsLevyConditioning X x C) (W : Time → ℝ)
    (hc : Continuous W) (hWn : ∀ a, 0 ≤ W a)
    (hOcc : ∀ b : ℝ, 0 ≤ b →
       (∫⁻ t in Ici (0 : ℝ), C.tilted {w | X.path (Real.toNNReal t) w ∈ Icc (0 : ℝ) b}) =
        ∫⁻ y in Icc (0 : ℝ) b, ENNReal.ofReal ((y/(x : ℝ)) *
         (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))))) :
    C.tilted univ = 1 ∧
      (∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop) ∧
      C.tilted {w | Tendsto (fun t : Time => X.path t w) atTop atTop} = 1 := by sorry
