-- Prove2me | Theorems.hex_67.hex_58.Thm_RefractedLevy2010_Bridges_finiteJumpRefractionExists
-- name    : RefractedLevy2010.Bridges.finiteJumpRefractionExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:50:40.039582+00:00
-- url     : https://prove2.me/theorems/6758a046-0ac7-5b4d-bfde-d5fe7398814f
-- title:
--   Exact deterministic refraction for any finite jump path with positive drift above the payout rate
-- statement:
--   Between jumps the solution is explicitly affine below and above the threshold. At each jump restart the segment, carrying forward the previous occupation integral.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set
noncomputable section

theorem RefractedLevy2010.Bridges.finiteJumpRefractionExists (d δ b : ℝ) (hδ : 0 < δ) (hd : δ < d)
    (loss : List (ℝ × ℝ) → ℝ → ℝ)
    (hNil : ∀ t, loss [] t = 0)
    (hCons : ∀ a j js t, loss ((a,j)::js) t = if t<a then 0 else j + loss js (t-a))
    (js : List (ℝ × ℝ)) (hj : ∀ S ∈ js, 0 ≤ S.1) (x : ℝ) :
    ∃ w : ℝ → ℝ, Measurable w ∧ ∀ t ≥ 0, w t = x+d*t-loss js t-δ *
      ∫ s in (0 : ℝ)..t, if b < w s then (1 : ℝ) else 0  := by sorry
