-- Prove2me | Theorems.hex_b0.hex_e7.Thm_Mata2024_Bridges_canonicalStitchedBandReflection
-- name    : Mata2024.Bridges.canonicalStitchedBandReflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:50:16.213277+00:00
-- url     : https://prove2.me/theorems/b0e7e9c5-39cd-5623-9108-6ebd1542ac15
-- title:
--   Canonical switching reflection with explicit cash recursion
-- statement:
--   Canonical switching reflection with explicit cash recursion. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem Mata2024.Bridges.canonicalStitchedBandReflection (X : ℝ → ℝ) (hXm : Measurable X) (x : ℝ)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0)
    (N : ℝ → ℕ) (hNm : Measurable N) (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1))
    (Y : ℕ → ℝ → ℝ) (mark b : ℕ → ℝ)
    (CL CR : ℕ → ℝ → ℝ → ℝ)
    (hX : ∀ t ≥ 0, X t =
      (∑ j ∈ Finset.range (N t),(Y j (τ (j+1)-τ j)+mark j))+Y (N t) (t-τ (N t)))
    (hLocal : ∀ n z, ∃ U V : StieltjesFunction ℝ,
      (∀ s < 0, U s = 0) ∧ (∀ s < 0, V s = 0) ∧
      (∀ s ≥ 0, U s = CL n z s ∧ V s = CR n z s) ∧
      (∀ s ≥ 0, z+Y n s-U s+V s ∈ Icc 0 (b n)) ∧
      U.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = b n}ᶜ = 0 ∧
      V.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = 0}ᶜ = 0 ∧ U.measure ⟂ₘ V.measure) :
    let d (n : ℕ) := τ (n+1)-τ n
    let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
    let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
    let z : ℕ → ℝ := Nat.rec x (fun n y => y+Y n (d n)+mark n-l n y+r n y)
    ∃ L R : StieltjesFunction ℝ,
      (∀ t < 0, L t = 0) ∧ (∀ t < 0, R t = 0) ∧
      (∀ t ≥ 0, x+X t-L t+R t ∈ Icc 0 (b (N t))) ∧
      L.measure {t | 0 ≤ t ∧ x+X t-L t+R t = b (N t)}ᶜ = 0 ∧
      R.measure {t | 0 ≤ t ∧ x+X t-L t+R t = 0}ᶜ = 0 ∧ L.measure ⟂ₘ R.measure ∧
      ∀ t ≥ 0, L t = (∑ j ∈ Finset.range (N t),l j (z j)) + CL (N t) (z (N t)) (t-τ (N t)) ∧
        R t = (∑ j ∈ Finset.range (N t),r j (z j)) + CR (N t) (z (N t)) (t-τ (N t)) := by sorry
