-- Prove2me | Theorems.hex_84.hex_84.Thm_DeGiorgi_eLpNorm_const_average_le
-- name    : DeGiorgi.eLpNorm_const_average_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:32:12.308986+00:00
-- url     : https://prove2.me/theorems/8484f87a-87c7-54d7-88dc-f63adf49a642
-- title:
--   De Giorgi: e Lp Norm const average le
-- statement:
--   **Jensen's inequality for `eLpNorm`**: the `L^p` norm of a constant equal to
--   the average is at most the `L^p` norm of the function.
--
--   For `1 ≤ p < ⊤`, an integrable `f`, and a finite measure `μ`:
--     `eLpNorm (fun _ => ⨍ x, f x ∂μ) p μ ≤ eLpNorm f p μ`
--
--   This is a consequence of Jensen's inequality for the convex function `t ↦ |t|^p`,
--   proved here via Hölder's inequality (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`)
--   combined with the norm bound for the Bochner integral average.
--
--   The proof avoids `EuclideanSpace` and works for any real-valued integrable function.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L123-L189
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevPoincare.lean#L123-L189

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.eLpNorm_const_average_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : α → ℝ} (hf : Integrable f μ) :
    eLpNorm (fun _ => ⨍ x, f x ∂μ) p μ ≤ eLpNorm f p μ := by sorry
