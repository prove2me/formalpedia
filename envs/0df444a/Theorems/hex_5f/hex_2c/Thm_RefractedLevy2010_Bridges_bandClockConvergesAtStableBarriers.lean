-- Prove2me | Theorems.hex_5f.hex_2c.Thm_RefractedLevy2010_Bridges_bandClockConvergesAtStableBarriers
-- name    : RefractedLevy2010.Bridges.bandClockConvergesAtStableBarriers
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:18.804254+00:00
-- url     : https://prove2.me/theorems/5f2c636d-fa52-5a5c-925b-6bf0efb40ffc
-- title:
--   UOC convergence gives two-sided clock convergence at stable barriers
-- statement:
--   Use both nearby truncated clocks to sandwich the exact strict clock, then remove the deterministic truncation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bandClockConvergesAtStableBarriers {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (V : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) (l a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hStrong : ∀ (K : ℝ≥0) (e : ℝ), 0 < e →
      ∀ᶠ n in atTop, ∀ t ≤ K, |V n t ω-U t ω| ≤ e)
    (hInner : Tendsto (fun j => min (lower U (l+ε j) ω) (upper U (a-ε j) ω)) atTop
      (𝓝 (min (lower U l ω) (upper U a ω))))
    (hOuter : Tendsto (fun j => min (lower U (l-ε j) ω) (upper U (a+ε j) ω)) atTop
      (𝓝 (min (lower U l ω) (upper U a ω)))) :
    Tendsto (fun n => min (lower (V n) l ω) (upper (V n) a ω)) atTop
      (𝓝 (min (lower U l ω) (upper U a ω)))  := by sorry
