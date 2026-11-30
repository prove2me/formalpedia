-- Prove2me | Theorems.hex_aa.hex_0d.Thm_Hadamard_OrderOne_ncard_zeros_le_of_order_le_one
-- name    : Hadamard.OrderOne.ncard_zeros_le_of_order_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:41.63732+00:00
-- url     : https://prove2.me/theorems/aa0d7c25-9b49-5976-bdb8-436335106432
-- title:
--   Order One: ncard zeros le of order le one
-- statement:
--   The Order One construction uses the ncard zeros le of order le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L106-L242
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/ZeroCountingBounds.lean#L106-L242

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

theorem Hadamard.OrderOne.ncard_zeros_le_of_order_le_one
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_simple : ∀ ρ : Z.Zero, deriv f (Z.z ρ) ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r →
        (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ) ≤
          ((2 * r) ^ ((1 : ℝ) + ε) - Real.log ‖f 0‖) / Real.log 2 := by sorry
