-- Prove2me | Theorems.hex_99.hex_05.Thm_RefractedLevy2010_Bridges_upperClockConvergesAtStableBarrier
-- name    : RefractedLevy2010.Bridges.upperClockConvergesAtStableBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:49.777945+00:00
-- url     : https://prove2.me/theorems/990572ab-2f55-5572-9c05-0cb990f19e6e
-- title:
--   An upper clock converges at a stable barrier under compact uniform path convergence
-- statement:
--   An upper clock converges at a stable barrier under compact uniform path convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.upperClockConvergesAtStableBarrier {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (V : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hStrong : ∀ (K : ℝ≥0) (e : ℝ), 0 < e →
      ∀ᶠ n in atTop, ∀ t ≤ K, |V n t ω-U t ω| ≤ e)
    (hInner : Tendsto (fun j => upper U (a-ε j) ω) atTop
      (𝓝 (upper U a ω)))
    (hOuter : Tendsto (fun j => upper U (a+ε j) ω) atTop
      (𝓝 (upper U a ω))) :
    Tendsto (fun n => upper (V n) a ω) atTop
      (𝓝 (upper U a ω))  := by sorry
