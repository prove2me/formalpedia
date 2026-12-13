-- Prove2me | Theorems.hex_a2.hex_b4.Thm_KLP2012_Bridges_finiteControlledBudgetLedger
-- name    : KLP2012.Bridges.finiteControlledBudgetLedger
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:51.725556+00:00
-- url     : https://prove2.me/theorems/a2b4255a-985a-53b6-adc9-6d1c82f85953
-- title:
--   Telescope the finite controlled budget through its stopped cells
-- statement:
--   The reserve-value differences telescope exactly to the nonnegative stopped value. Add the expected inequalities only for the active cells.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.finiteControlledBudgetLedger {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (F C : ℕ → Ω → ℝ) (k : Ω → ℕ) (e : ℕ → ℝ) (v : ℝ)
    (h0 : ∀ ω,F 0 ω=v)
    (hPos : ∀ i ω,0≤F i ω)
    (hV : Integrable (fun _ : Ω=>v) P)
    (hF : ∀ i≤n, Integrable (fun ω=>F (min i (k ω)) ω) P)
    (hC : ∀ i<n,Integrable (fun ω=>if i<k ω then C i ω else 0) P)
    (hStep : ∀ i<n,
      (∫ ω, (F (min (i+1) (k ω)) ω-F (min i (k ω)) ω)+
        (if i<k ω then C i ω else 0) ∂P) ≤ e i) :
    (∫ ω, ∑ i ∈ Finset.range n, (if i<k ω then C i ω else 0) ∂P)
      ≤ (∫ _ : Ω,v ∂P)+∑ i ∈ Finset.range n,e i  := by sorry
