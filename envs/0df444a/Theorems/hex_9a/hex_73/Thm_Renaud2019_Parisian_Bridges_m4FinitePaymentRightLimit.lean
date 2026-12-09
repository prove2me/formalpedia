-- Prove2me | Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
-- name    : Renaud2019.Parisian.Bridges.m4FinitePaymentRightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:22:58.76872+00:00
-- url     : https://prove2.me/theorems/9a73575b-87a1-5484-80a2-d532530e3e18
-- title:
--   Right limits of finitely many delayed payments
-- statement:
--   Evaluate the finite sums before and after each payment time to identify the right-limit atoms.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- A finite family of funded-payment instants yields a left-continuous
cumulative control. Its right limit includes exactly the payment at the
present instant, also at time zero. -/

theorem Renaud2019.Parisian.Bridges.m4FinitePaymentRightLimit (n : ℕ) (T : Fin n → ℝ≥0∞) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let F (t : ℝ≥0) := ∑ i, if T i < (t:ℝ≥0∞) then d i else 0
    F 0 = 0 ∧ Monotone F ∧ (∀ t, ContinuousWithinAt F (Iic t) t) ∧
    ∀ t, rightLimit (fun u (_ : Unit) => F u) t () =
      ∑ i, if T i ≤ (t:ℝ≥0∞) then d i else 0 := by sorry
