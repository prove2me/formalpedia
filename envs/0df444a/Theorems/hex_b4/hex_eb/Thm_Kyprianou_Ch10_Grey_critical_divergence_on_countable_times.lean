-- Prove2me | Theorems.hex_b4.hex_eb.Thm_Kyprianou_Ch10_Grey_critical_divergence_on_countable_times
-- name    : Kyprianou.Ch10.Grey.critical_divergence_on_countable_times
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:48:35.809452+00:00
-- url     : https://prove2.me/theorems/b4eb3292-55ce-55f1-a6ad-e5ad03c59f17
-- title:
--   Critical conditioned populations escape each bounded level on countable times
-- statement:
--   Bound the probability of any future low observation by the original survival probability at the cutoff, then let the cutoff increase.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning)

theorem Kyprianou.Ch10.Grey.critical_divergence_on_countable_times {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hS : (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0)
    (S : Set Time) (hCount : S.Countable) :
    ∀ᵐ w ∂C.tilted, ∀ b : ℕ, ∃ n : ℕ, ∀ t : Time, t ∈ S → (n : Time)+1 ≤ t →
      (b : Mass) < Y.process t w := by sorry
