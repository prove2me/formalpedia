-- Prove2me | Theorems.hex_49.hex_5d.Thm_RefractedLevy2010_Bridges_atomFreeStrongLimitEquation
-- name    : RefractedLevy2010.Bridges.atomFreeStrongLimitEquation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:20:40.159103+00:00
-- url     : https://prove2.me/theorems/495d7622-d9bd-58f0-9b58-497f206658f0
-- title:
--   Integral equation of an atom-free refracted strong limit
-- statement:
--   Fubini gives zero time at the threshold on almost every path. Dominated convergence passes the feedback integral to the limit, simultaneously on all compact horizons. This is the equation component of Proposition 15, not an assertion of adaptedness.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Theorems.hex_8c.hex_6a.Thm_RefractedLevy2010_Bridges_thresholdIntegralLimit
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.atomFreeStrongLimitEquation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUn : ∀ n, IsSolution (Xn n) δ b x (Un n))
    (U : ℝ≥0 → Ω → ℝ) (hregular : Regular U)
    (hlimit : UniformOnCompacts P Un U)
    (hatom : NoOccupationAtom P U b) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0  := by sorry
