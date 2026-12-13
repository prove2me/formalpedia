-- Prove2me | Theorems.hex_55.hex_82.Thm_RefractedLevy2010_Bridges_translatedTiltQuotient
-- name    : RefractedLevy2010.Bridges.translatedTiltQuotient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:16.376024+00:00
-- url     : https://prove2.me/theorems/558277cc-e0d2-517d-9cc6-3bf3feb36ed1
-- title:
--   Translated normalized scales converge uniformly on every compact interval
-- statement:
--   Divide the convergent tilted values and transfer monotonicity to translated compacts.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.translatedTiltQuotient (W : ℝ → ℝ) (p L : ℝ) (hL : 0 < L)
    (hWmon : Monotone W)
    (hLim : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x))
    (hMax : ∀ x, Real.exp (-p*x)*W x ≤ L)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < W (an n)) :
    (∀ z, Tendsto (fun n => W (an n+z)/W (an n)) atTop (𝓝 (Real.exp (p*z)))) ∧
    (∀ l u : ℝ, TendstoUniformlyOn (fun n z => W (an n+z)/W (an n))
      (fun z => Real.exp (p*z)) atTop (Icc l u)) ∧
    ∀ᶠ n in atTop, ∀ z : ℝ, W (an n+z)/W (an n) ≤ 2*Real.exp (p*z)  := by sorry
