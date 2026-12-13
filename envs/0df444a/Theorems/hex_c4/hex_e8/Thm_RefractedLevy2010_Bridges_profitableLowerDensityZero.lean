-- Prove2me | Theorems.hex_c4.hex_e8.Thm_RefractedLevy2010_Bridges_profitableLowerDensityZero
-- name    : RefractedLevy2010.Bridges.profitableLowerDensityZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:57.956044+00:00
-- url     : https://prove2.me/theorems/c4e84507-03b0-5f70-b19b-7543880da9a4
-- title:
--   Undiscounted killed occupation density in the profitable case
-- statement:
--   Use monotone convergence of occupation in the discount parameter and bounded local convergence of the positive-discount density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem RefractedLevy2010.Bridges.profitableLowerDensityZero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hm : Integrable (X.X 1) P) (hprofit : δ < ∫ ω,X.X 1 ω ∂P)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) 0 V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U 0 (lower U 0) (fun y => if 0 ≤ y then
      w W V δ b x 0 * (1-δ*W (b-y))/(1-δ*W b) - kernel W V δ b x y else 0)  := by sorry
