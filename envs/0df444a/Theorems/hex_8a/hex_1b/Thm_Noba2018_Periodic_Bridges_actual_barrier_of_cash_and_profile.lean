-- Prove2me | Theorems.hex_8a.hex_1b.Thm_Noba2018_Periodic_Bridges_actual_barrier_of_cash_and_profile
-- name    : Noba2018.Periodic.Bridges.actual_barrier_of_cash_and_profile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:59:23.934986+00:00
-- url     : https://prove2.me/theorems/8a1b47ab-1eda-588b-8259-be30431ad19c
-- title:
--   Assemble the actual barrier cash from its one-step profile
-- statement:
--   Assemble the actual barrier cash from its one-step profile.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_cc.hex_ec.Thm_Noba2018_Periodic_Bridges_arrival_bellman_uniqueness
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
open MeasureTheory Set
open scoped ENNReal

theorem Noba2018.Periodic.Bridges.actual_barrier_of_cash_and_profile {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r b : ℝ) (hb : 0 ≤ b) (W V : ℝ → ℝ)
    (T : ℕ → Ω → ℝ≥0)
    (K : ℝ → Measure ℝ) (ρ C : ℝ≥0∞) (hρ : ρ < 1) (hC : C ≠ ⊤)
    (hMass : ∀ x ≥ 0, (K x) univ ≤ ρ)
    (hSupp : ∀ x ≥ 0, ∀ᵐ y ∂K x, 0 ≤ y)
    (hProfile : ∀ x ≥ 0, ENNReal.ofReal (profile L q r W V b x) =
      ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) ∂K x)
    (hCap : ∀ x ∈ Icc (0:ℝ) b, ENNReal.ofReal (profile L q r W V b x) ≤ C)
    (hmE : ∀ x n, Measurable (fun w => pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n))
    (hCash : let E := fun n x => ∫⁻ w, pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q x b n ∂P
      (∀ n, Measurable (E n)) ∧
      (∀ x ≥ 0, E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K x) ∧
      (∀ n x, 0 ≤ x → E (n+1) x = ∫⁻ y, E n (min b y) ∂K x)) :
    ∀ x ≥ 0, actualBarrier L q x b T = ENNReal.ofReal (profile L q r W V b x) := by sorry
