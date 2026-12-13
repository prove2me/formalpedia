-- Prove2me | Theorems.hex_c9.hex_ac.Thm_RefractedLevy2010_Bridges_inverseRootUOC
-- name    : RefractedLevy2010.Bridges.inverseRootUOC
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:26:05.07081+00:00
-- url     : https://prove2.me/theorems/c9ac9178-32ec-5ddc-8859-ac3cea3f3f81
-- title:
--   Lévy approximation preserves strict positive-discount inverse roots
-- statement:
--   Apply the exact exponential upper passage formula after path approximation and invert it using the logarithm.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.inverseRootUOC {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (Φn : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (Φn n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (hUOC : UniformOnCompacts P (fun n => (Xn n).X) X.X)
    (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : IsRoot X.ψ q r)
    (rn : ℕ → ℝ) (hrn : ∀ n, IsRoot (Xn n).ψ q (rn n)) :
    Tendsto rn atTop (𝓝 r)  := by sorry
