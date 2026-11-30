-- Prove2me | Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
-- name    : Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:25:34.582722+00:00
-- url     : https://prove2.me/theorems/4f742fe0-9448-430c-ae45-117fa2e8603b
-- title:
--   Order One: mem zeros Ball Finset of entire iff
-- statement:
--   The Order One construction uses the mem zeros Ball Finset of entire iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L75-L86
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean#L75-L86

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Filter Metric MeromorphicOn Real
open Hadamard.OrderOne

theorem Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (n : ℕ) (ρ : Z.Zero) :
    ρ ∈ zerosBallFinset_of_entire (hf_entire := hf_entire) (Z := Z) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n ↔
      ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n := by sorry
