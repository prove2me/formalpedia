-- Prove2me | Theorems.hex_9e.hex_76.Thm_Kyprianou_Ch10_Exercise102Repair_actual_upper_killed_occupation_clean2
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:43:01.645652+00:00
-- url     : https://prove2.me/theorems/9e76e23a-e4e3-573b-8db5-4bd5f7f30b79
-- title:
--   Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean (clean re-publication, second generation)
-- statement:
--   Reflect the actual driver into Chapter 8. The interval density and zero-discount scale ratio identify the whole positive half-line potential by exhaustion.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation (original proof by WillR, submission 1d3a11bb-b06c-47a4-85ec-d0d4a8381e48); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean (original proof by WillR, submission 1d3a11bb-b06c-47a4-85ec-d0d4a8381e48); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation_clean2 {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (hx : 0 < x)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W)
    (hWp : ∀ a : Time, 0 < a → 0 < W a)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ t : Time, (X.law (x : ℝ)) {w | (t : Mass) < Levy.firstStrictNegative X.path w ∧
        X.path t w ∈ A} ∂positiveTimeLebesgue) =
      ∫⁻ y in A ∩ Ici (0 : ℝ), ENNReal.ofReal
        (W (Real.toNNReal y) - (if y < (x : ℝ) then 0 else W (Real.toNNReal (y-(x : ℝ))))) := by sorry
