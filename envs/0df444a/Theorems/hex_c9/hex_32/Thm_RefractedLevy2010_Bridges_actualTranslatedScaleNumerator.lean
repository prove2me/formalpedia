-- Prove2me | Theorems.hex_c9.hex_32.Thm_RefractedLevy2010_Bridges_actualTranslatedScaleNumerator
-- name    : RefractedLevy2010.Bridges.actualTranslatedScaleNumerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:53.631675+00:00
-- url     : https://prove2.me/theorems/c932fbc7-440b-576f-a80a-ec9e81f29c1d
-- title:
--   Translated exact refracted scale has the h-function limit
-- statement:
--   Use the finite positive scale tilt and integrate the translated convolution by parts.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.actualTranslatedScaleNumerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q p : ℝ) (hδ : Standing X δ) (hq : 0 < q) (hp : IsRoot X.ψ q p)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < an n)
    (hNB : ∀ n, 0 ≤ an n+b) :
    ∀ x : ℝ, Tendsto (fun n => w W V δ (b+an n) (x+an n) 0/W (an n)) atTop
      (𝓝 (h V δ b p x))  := by sorry
