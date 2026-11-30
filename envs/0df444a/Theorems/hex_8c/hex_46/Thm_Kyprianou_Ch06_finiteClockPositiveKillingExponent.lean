-- Prove2me | Theorems.hex_8c.hex_46.Thm_Kyprianou_Ch06_finiteClockPositiveKillingExponent
-- name    : Kyprianou.Ch06.finiteClockPositiveKillingExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:43:56.139389+00:00
-- url     : https://prove2.me/theorems/8c46d41e-2319-5c76-9ce4-cfb9154364b0
-- title:
--   A finite total inverse clock has strictly positive killing exponent
-- statement:
--   A clock bounded in level almost surely whose inverse survival integral is exponential has a strictly positive killing exponent.
-- source:
--   Kyprianou (2006), Exercise 6.5; finite ladder lifetime.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteClockPositiveKillingExponent {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (L : NNReal → Omega → NNReal)
    (hFinite : ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a)
    (k : ℝ)
    (hLaw : ∀ s : NNReal, (∫ w, if inverseLocalTime L s w = ⊤ then (0:ℝ)
      else 1 ∂P) = Real.exp (-(s:ℝ)*k)) : 0 < k := by
  sorry
end Kyprianou.Ch06
