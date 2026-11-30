-- Prove2me | Theorems.hex_9b.hex_01.Thm_Hadamard_OrderOne_sum_multiplicity_zeros_le_rpow_of_order_le
-- name    : Hadamard.OrderOne.sum_multiplicity_zeros_le_rpow_of_order_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:59:08.604464+00:00
-- url     : https://prove2.me/theorems/9b012d7d-8d17-4765-beee-8261950f4af9
-- title:
--   Order One: sum multiplicity zeros le rpow of order le
-- statement:
--   **General-order multiplicity-weighted zero counting, clean form.**
--
--   The `order f ≤ lam` analogue of `sum_multiplicity_zeros_le_rpow`, giving a
--   constant bound of the form `C * r ^ (lam + ε)` for `r` large. Obtained by
--   composing the general-order Jensen bound with a rewrite to absorb the
--   `log ‖f 0‖` term.
--
--   This is Step 1 of `tmp-conway/HadamardGeneral.lean` (used to derive
--   summability of `∑ mult(ρ) / ‖ρ‖^(p+1)` under order `≤ lam`).
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/TailEstimates.lean#L158-L230
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/TailEstimates.lean#L158-L230

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real

theorem Hadamard.OrderOne.sum_multiplicity_zeros_le_rpow_of_order_le
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) {lam : ℝ} (hf_order_le : order f ≤ lam)
    (hlam_nonneg : 0 ≤ lam)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ C : ℝ, 0 ≤ C ∧
        ∀ r : ℝ, R₀ ≤ r →
          (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≤
            C * r ^ (lam + ε) := by sorry
