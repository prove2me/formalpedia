-- Prove2me | Theorems.hex_83.hex_69.Thm_KLP2012_Bridges_strictRuinDeterministicRestart
-- name    : KLP2012.Bridges.strictRuinDeterministicRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:36.177183+00:00
-- url     : https://prove2.me/theorems/8369aa84-c167-59a2-8924-e43f7ad366d1
-- title:
--   Split the strict ruin clock at a surviving deterministic horizon
-- statement:
--   If all positive-time reserves through s are nonnegative, every negative reserve is uniquely located at s+u with u>0. Translate the infimum.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.strictRuinDeterministicRestart {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (ω : Ω)
    (h : ∀ s : ℝ≥0,0<s → s≤t → b≤Y s ω) :
    lower Y b ω = (t:ℝ≥0∞)+lower (fun u η=>Y (t+u) η) b ω  := by sorry
