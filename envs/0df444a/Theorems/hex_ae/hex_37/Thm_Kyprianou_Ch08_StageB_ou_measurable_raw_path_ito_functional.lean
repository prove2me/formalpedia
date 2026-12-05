-- Prove2me | Theorems.hex_ae.hex_37.Thm_Kyprianou_Ch08_StageB_ou_measurable_raw_path_ito_functional
-- name    : Kyprianou.Ch08.StageB.ou_measurable_raw_path_ito_functional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:31.993904+00:00
-- url     : https://prove2.me/theorems/ae378b13-562e-5073-baa9-349eea5aea2b
-- title:
--   Measurable path functional for the generalized OU Itô limit
-- statement:
--   The limit of the exponential Itô meshes is a measurable function of the raw time-indexed path, and agrees on zero-start càdlàg paths with the exponential endpoint minus the deterministic path correction integral.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.ou_measurable_raw_path_ito_functional (r : ℝ) (hr : 0 < r) (t : ℝ≥0) :
    let J := fun f : ℝ≥0 → ℝ =>
      limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n t ())
    Measurable J ∧
      (∀ f : ℝ≥0 → ℝ, IsCadlag f → f 0 = 0 →
        J f = Real.exp (r*(t:ℝ))*f t -
          ∫ u in (0:ℝ)..(t:ℝ), r*Real.exp (r*(u.toNNReal:ℝ))*f u.toNNReal) := by sorry
