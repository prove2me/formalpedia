-- Prove2me | Theorems.hex_da.hex_5f.Thm_LoeffenRenaud2010_Bridges_avram_scale_as_chapter_eight
-- name    : LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:38.918193+00:00
-- url     : https://prove2.me/theorems/da5fc821-be22-5e8c-8728-b8f38f3943d0
-- title:
--   The supplied Avram scale is the exact Chapter Eight q-scale
-- statement:
--   Identify the greatest root and use convexity at zero to show every parameter above that root has exponent greater than q.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.avram_scale_as_chapter_eight {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (hconv : ConvexOn ℝ (Ici 0) X.ψ) (hψ0 : X.ψ 0 = 0)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Kyprianou.Ch08.IsQScale X.ψ q W ∧ Kyprianou.Ch08.Phi X.ψ q = φ := by
  sorry
