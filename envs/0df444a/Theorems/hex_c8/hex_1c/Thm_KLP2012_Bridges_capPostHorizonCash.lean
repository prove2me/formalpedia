-- Prove2me | Theorems.hex_c8.hex_1c.Thm_KLP2012_Bridges_capPostHorizonCash
-- name    : KLP2012.Bridges.capPostHorizonCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:30.858055+00:00
-- url     : https://prove2.me/theorems/c81c32ff-bb24-5079-a06e-bbd78c55bcf1
-- title:
--   Pathwise constant-cap cash after a deterministic horizon
-- statement:
--   On survival, translate the strict ruin clock and discount. Otherwise the post-horizon integral vanishes.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.capPostHorizonCash {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (Y : Ω → ℝ≥0 → ℝ) (q δ : ℝ)
    (F : ℝ × (ℝ≥0 → ℝ) → ℝ)
    (hTail : ∀ ω u,U (s+u) ω=U s ω+Y ω u-δ*(u:ℝ))
    (hF : ∀ ω,F (U s ω,Y ω) =
      ∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<
        lower (fun u (_ : Unit)=>U s ω+Y ω u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ)
    (ω : Ω) :
    let A := {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}
    (∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < lower U 0 ω},Real.exp (-q*t)*δ) =
      A.indicator (fun w=>Real.exp (-q*(s:ℝ))*F (U s w,Y w)) ω  := by sorry
