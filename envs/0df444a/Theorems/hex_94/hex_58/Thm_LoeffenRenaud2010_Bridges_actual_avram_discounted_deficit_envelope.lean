-- Prove2me | Theorems.hex_94.hex_58.Thm_LoeffenRenaud2010_Bridges_actual_avram_discounted_deficit_envelope
-- name    : LoeffenRenaud2010.Bridges.actual_avram_discounted_deficit_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:49:15.7415+00:00
-- url     : https://prove2.me/theorems/94584afa-f82e-53a8-a7f0-b8096915c71f
-- title:
--   The actual discounted deficit is bounded by the jump envelope
-- statement:
--   Use the admissible strategy’s causing jump bound at positive ruin, treating immediate and infinite ruin separately.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_discounted_deficit_envelope {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x a : ℝ) (ha : 0 ≤ a) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (B : ℝ≥0∞)
    (hB : let j := fun t : ℝ≥0 => X.X t w - Function.leftLim (fun s => X.X s w) t
      B = ∫⁻ p, ((Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2) *
          ENNReal.ofReal (Real.exp (-a * (p.1 : ℝ)))
        ∂((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ j s ≠ 0}).map (fun s => (s,j s))))
    (hfin : B ≠ ⊤)
    (hneg : ruinTime X x D w ≠ ⊤ → LoeffenRenaud2010.terminalSurplus X x D w ≤ 0)
    (hzero : ruinTime X x D w = 0 → LoeffenRenaud2010.terminalSurplus X x D w = 0) :
    ‖LoeffenRenaud2010.discountedTerminal X (2*a) x 0 1 D w‖ ≤
      (if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-a * (ruinTime X x D w).toReal)) * (1+B.toReal) := by
  sorry
