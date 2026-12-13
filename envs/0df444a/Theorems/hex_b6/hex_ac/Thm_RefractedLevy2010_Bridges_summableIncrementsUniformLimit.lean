-- Prove2me | Theorems.hex_b6.hex_ac.Thm_RefractedLevy2010_Bridges_summableIncrementsUniformLimit
-- name    : RefractedLevy2010.Bridges.summableIncrementsUniformLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:00:02.243882+00:00
-- url     : https://prove2.me/theorems/b6ac04e1-7515-515e-a039-dbb0611c9fb0
-- title:
--   Summable adjacent increments give compact-uniform convergence
-- statement:
--   Summable adjacent increments give compact-uniform convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter Finset
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.summableIncrementsUniformLimit {A : Type*} {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]
    (F : ℕ → A → E) (S : A → ℕ) (d : ℕ → ℝ) (hd : Summable d)
    (hF : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x, S x ≤ k → dist (F n x) (F (n+1) x) ≤ d n) :
    ∃ f : A → E, (∀ x,Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ k : ℕ,TendstoUniformlyOn F f atTop {x | S x ≤ k}  := by sorry
