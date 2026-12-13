-- Prove2me | Theorems.hex_c1.hex_57.Thm_KLP2012_Bridges_policyValueLeOptimal
-- name    : KLP2012.Bridges.policyValueLeOptimal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:33:18.779548+00:00
-- url     : https://prove2.me/theorems/c1571bae-0642-5deb-9cd2-6988df31c120
-- title:
--   Any single admissible rate is dominated by the exact optimal supremum
-- statement:
--   The rate admissibility conditions do not depend on initial reserve, so the single rate extends to a family. The cap annuity makes the supremum finite.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.policyValueLeOptimal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ x : ℝ) (hq : 0<q) (hδ : 0≤δ) (hx : 0≤x)
    (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l) :
    strategyValue X q x δ l ≤ optimalValue X q δ x  := by sorry
