-- Prove2me | Theorems.hex_4c.hex_c8.Thm_Kyprianou_Ch07_Bridges_ratioIntegralFiniteUnderBoundedAdditiveDenominator
-- name    : Kyprianou.Ch07.Bridges.ratioIntegralFiniteUnderBoundedAdditiveDenominator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:54:12.56833+00:00
-- url     : https://prove2.me/theorems/4cc886b9-6dc3-43ca-b102-8216f116fc4b
-- title:
--   Adding a finite constant to a uniformly positive ratio denominator preserves finiteness
-- statement:
--   Adding a finite constant to an almost surely finite denominator that is bounded below by a positive constant changes the reciprocal by at most a finite multiplicative factor. Hence the two ratio integrals are simultaneously finite or infinite.
-- source:
--   Erickson (1973), The strong law of large numbers when the mean is undefined, Lemma 1 and Corollary 4; Sato (2001), Theorem 5.8.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.ratioIntegralFiniteUnderBoundedAdditiveDenominator {Omega : Type} [MeasurableSpace Omega] (mu : Measure Omega)
    (a b : Omega → ENNReal) (c d : ENNReal)
    (hc : c<⊤) (hd : 0<d) (hd' : d<⊤)
    (hb : ∀ᵐ w ∂mu, d≤b w ∧ b w<⊤) :
    (∫⁻ w,a w / b w ∂mu)<⊤ ↔ (∫⁻ w,a w / (c+b w) ∂mu)<⊤ := by
  sorry
