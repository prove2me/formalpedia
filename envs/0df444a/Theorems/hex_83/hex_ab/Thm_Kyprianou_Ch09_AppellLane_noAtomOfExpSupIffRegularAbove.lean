-- Prove2me | Theorems.hex_83.hex_ab.Thm_Kyprianou_Ch09_AppellLane_noAtomOfExpSupIffRegularAbove
-- name    : Kyprianou.Ch09.AppellLane.noAtomOfExpSupIffRegularAbove
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:56.866059+00:00
-- url     : https://prove2.me/theorems/83abee29-e592-5b86-b8c8-e76360a2c09d
-- title:
--   No atom at zero exactly when zero is regular above
-- statement:
--   For a pathwise locally bounded process starting at zero, whose independent exponential-horizon maximum is almost surely measurable, that maximum has no atom at zero iff the process almost surely visits the positive half-line in every neighbourhood of time zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch09.AppellLane.noAtomOfExpSupIffRegularAbove {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hBdd : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t))
    (hfinite : ν {u | e u = ⊤} = 0)
    (hTail : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (Y : Ω × E → ℝ) (hYdef : ∀ p, Y p = sSup ((fun s => X s p.1) ''
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}))
    (hY : AEMeasurable Y (P.prod ν)) :
    (P.prod ν) {p | Y p = 0} = 0 ↔
      ∀ᵐ w ∂P, ∀ ε : ℝ≥0, 0 < ε →
        ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < X t w := by sorry
