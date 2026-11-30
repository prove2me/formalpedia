-- Prove2me | Theorems.hex_6a.hex_7c.Thm_Hadamard_OrderOne_sum_multiplicity_zeros_le_of_order_le_one
-- name    : Hadamard.OrderOne.sum_multiplicity_zeros_le_of_order_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:51.171322+00:00
-- url     : https://prove2.me/theorems/6a7cbdfc-b7d2-466d-a350-dc85ddeed6c4
-- title:
--   Order One: sum multiplicity zeros le of order le one
-- statement:
--   Multiplicity-weighted zero counting for a `ZeroSet` enumeration, in the order-`≤ 1` regime.
--
--   This bounds `∑ ord_ρ(f)` over zeros `ρ` with `‖Z.z ρ‖ ≤ r`, where `ord_ρ(f)` is the vanishing order
--   (`analyticOrderNatAt f (Z.z ρ)`).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L248-L525
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L248-L525

import Mathlib.Data.Set.Card
import Mathlib.Analysis.Analytic.Order
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Definitions.hex_9f.hex_16.Def_Hadamard_ZeroSet
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Real Filter Metric MeromorphicOn
open Hadamard.OrderOne

theorem Hadamard.OrderOne.sum_multiplicity_zeros_le_of_order_le_one
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≤
          ((2 * r) ^ ((1 : ℝ) + ε) - Real.log ‖f 0‖) / Real.log 2 := by sorry
