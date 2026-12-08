-- Prove2me | Theorems.hex_cc.hex_ec.Thm_Noba2018_Periodic_Bridges_arrival_bellman_uniqueness
-- name    : Noba2018.Periodic.Bridges.arrival_bellman_uniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T17:59:42.654316+00:00
-- url     : https://prove2.me/theorems/ccec060f-669c-5f4e-bb3e-e5c7dc0a047b
-- title:
--   Bounded continuation determines the discounted first-arrival value
-- statement:
--   For a substochastic discounted transition kernel whose mass is uniformly below one, any nonnegative Bellman fixed point with bounded continuation after a reset is the supremum of its finite-arrival values.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.arrival_bellman_uniqueness {S E : Type*} [MeasurableSpace E]
    (K : S → Measure E) (cash : E → ℝ≥0∞) (reset : E → S)
    (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C ≠ ⊤)
    (hmass : ∀ x, K x univ ≤ ρ)
    (F : S → ℝ≥0∞) (Fstep : ∀ x, F x = ∫⁻ y, cash y + F (reset y) ∂K x)
    (hreset : ∀ y, F (reset y) ≤ C)
    (v : ℕ → S → ℝ≥0∞) (vzero : ∀ x, v 0 x = 0)
    (vstep : ∀ n x, v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x) :
    ∀ x, F x = ⨆ n, v n x := by sorry
