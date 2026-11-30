-- Prove2me | Theorems.hex_9b.hex_16.Thm_Hadamard_OrderOne_ncard_zeros_le_rpow
-- name    : Hadamard.OrderOne.ncard_zeros_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:59:11.506564+00:00
-- url     : https://prove2.me/theorems/9b16b0cb-036e-4c69-81f5-bec12f29088b
-- title:
--   Order One: ncard zeros le rpow
-- statement:
--   The Order One construction uses the ncard zeros le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/TailEstimates.lean#L75-L147
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/TailEstimates.lean#L75-L147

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

theorem Hadamard.OrderOne.ncard_zeros_le_rpow
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_simple : ∀ ρ : Z.Zero, deriv f (Z.z ρ) ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ C : ℝ, 0 ≤ C ∧
        ∀ r : ℝ, R₀ ≤ r →
          (({ρ : Z.Zero | ‖Z.z ρ‖ ≤ r} : Set Z.Zero).ncard : ℝ) ≤ C * r ^ ((1 : ℝ) + ε) := by sorry
