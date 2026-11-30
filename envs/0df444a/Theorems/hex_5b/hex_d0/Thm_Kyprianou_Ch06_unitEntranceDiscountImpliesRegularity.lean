-- Prove2me | Theorems.hex_5b.hex_d0.Thm_Kyprianou_Ch06_unitEntranceDiscountImpliesRegularity
-- name    : Kyprianou.Ch06.unitEntranceDiscountImpliesRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:19:24.399307+00:00
-- url     : https://prove2.me/theorems/5bd00458-f38a-5829-91ef-44681f090107
-- title:
--   Unit discounted entrance expectation entails immediate regularity
-- statement:
--   If the killed discounted entrance-time expectation equals one then strict positive first entrance is zero almost surely, and regularity for the closed positive half-line follows.
-- source:
--   Kyprianou (2006), Exercise 6.6 and regularity.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem unitEntranceDiscountImpliesRegularity {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (h : (∫ w, let t := firstEntranceTime X 0 (Ioi (0:ℝ)) w
      if t = ⊤ then (0:ℝ) else Real.exp (-(((t.untopD 0 : NNReal):ℝ))) ∂P) = 1) :
    (∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi (0:ℝ)) w = 0) ∧
      IsRegularFor P X 0 (Ici 0) := by
  sorry
end Kyprianou.Ch06
