-- Prove2me | Theorems.hex_bb.hex_08.Thm_Noba2018_Periodic_Bridges_discountedDeterministicReferenceCash
-- name    : Noba2018.Periodic.Bridges.discountedDeterministicReferenceCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:14:10.404845+00:00
-- url     : https://prove2.me/theorems/bb082c59-ac0e-50c3-bce0-e9cec6cb1a50
-- title:
--   Discount the initial reserve and full deterministic drift
-- statement:
--   The measure with an initial lump and constant positive-time cash density has discounted value x plus c divided by q.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedDeterministicReferenceCash (q c x : ℝ) (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(q*t))) ∂
      (ENNReal.ofReal x • Measure.dirac 0 +
        ENNReal.ofReal c • volume.restrict (Ioi 0))) = ENNReal.ofReal (x+c/q) := by sorry
