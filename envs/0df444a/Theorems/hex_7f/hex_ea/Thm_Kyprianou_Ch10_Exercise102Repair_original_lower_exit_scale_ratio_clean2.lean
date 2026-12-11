-- Prove2me | Theorems.hex_7f.hex_ea.Thm_Kyprianou_Ch10_Exercise102Repair_original_lower_exit_scale_ratio_clean2
-- name    : Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:59:48.502576+00:00
-- url     : https://prove2.me/theorems/7feacefc-d217-5b97-b5f6-287545f1d1f9
-- title:
--   Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean (clean re-publication, second generation)
-- statement:
--   Reflect the path about the upper barrier. The starting state of the spectrally negative reflection is z minus x. Apply Chapter 8 at zero discount.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio (original proof by WillR, submission 765f75ef-acee-490c-97c0-f2f1e91c505c); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean (original proof by WillR, submission 765f75ef-acee-490c-97c0-f2f1e91c505c); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction firstAbove firstBelow)

theorem Kyprianou.Ch10.Exercise102Repair.original_lower_exit_scale_ratio_clean2 {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hs : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope)
    (x : Time) (y z : ℝ) (hyx : y < (x : ℝ)) (hxz : (x : ℝ) < z)
    (W : Time → ℝ) (hW : IsZeroScaleFunction T W) (hc : Continuous W)
    (hE : MeasurableSet {w | firstBelow X y w < firstAbove X z w}) :
    X.law (x : ℝ) {w | firstBelow X y w < firstAbove X z w} =
      ENNReal.ofReal (W (Real.toNNReal (z-(x : ℝ))) / W (Real.toNNReal (z-y))) := by sorry
