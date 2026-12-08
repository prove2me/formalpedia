-- Prove2me | Theorems.hex_67.hex_e0.Thm_LoeffenRenaud2010_Bridges_actual_avram_barrier_esscher_transform
-- name    : LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_transform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:56:18.189594+00:00
-- url     : https://prove2.me/theorems/67e0d31e-7f76-5c48-b815-b7b166caecfd
-- title:
--   The actual affine-barrier terminal Esscher transform at a positive barrier
-- statement:
--   Move the original process to its canonical path space, use the Chapter Eight reflected joint transform and translate its tilt back to the original stopped reserve.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_barrier_esscher_transform {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x b θ : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 0 < b) (hθ : 0 ≤ θ)
    (hDeriv : HasDerivAt W (deriv W b) b) (hNe : deriv W b ≠ 0) :
    let D := barrierStrategy X x b
    let A := fun y => Real.exp (θ*y) * Kyprianou.Ch08.Zscale (q-X.ψ θ)
        (Kyprianou.Ch08.tiltedScale θ W) y
    (∫ w, if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal + θ*LoeffenRenaud2010.terminalSurplus X x D w) ∂P) =
      A x - W x * ((q-X.ψ θ)*W b + θ*A b)/(deriv W b) := by
  sorry
