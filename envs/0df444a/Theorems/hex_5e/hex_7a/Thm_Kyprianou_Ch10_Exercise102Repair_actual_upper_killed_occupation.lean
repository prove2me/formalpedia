-- Prove2me | Theorems.hex_5e.hex_7a.Thm_Kyprianou_Ch10_Exercise102Repair_actual_upper_killed_occupation
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:36:33.826686+00:00
-- url     : https://prove2.me/theorems/5e7a38b5-bb9a-503e-90ed-eda2da66afe1
-- title:
--   The original positive-jump Lévy driver has the one-sided killed occupation density
-- statement:
--   Reflect the actual driver into Chapter 8. The interval density and zero-discount scale ratio identify the whole positive half-line potential by exhaustion.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)

theorem Kyprianou.Ch10.Exercise102Repair.actual_upper_killed_occupation {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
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
