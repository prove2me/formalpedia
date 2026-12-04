-- Prove2me | Theorems.hex_58.hex_67.Thm_EmulationResponseTimes_unique_deadline_in_window
-- name    : EmulationResponseTimes.unique_deadline_in_window
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T00:23:27.693741+00:00
-- url     : https://prove2.me/theorems/5867d005-ee39-5711-9c4b-67b7e0adbe89
-- title:
--   The unique deadline that separates two exponential response times in a closed observation window
-- statement:
--   Two models make the same observable response, with exponential waiting times and rates 0 < slow < fast. Given any closed window [lo,hi] with 0 ≤ lo ≤ hi, let p = log(fast/slow)/(fast - slow) and choose c = max(lo,min(hi,p)). Prove that c is in the window and uniquely maximizes the fast-minus-slow probability difference of having responded by a deadline t, namely exp(-slow t) - exp(-fast t). The claim includes a singleton window and windows that exclude p.
-- source:
--   Analytical companion to the finite-recording-grid exercise. Exponential holding times in finite continuous-time Markov chains are discussed by T. Spork et al. (2025), https://doi.org/10.1007/978-3-031-98679-6_3 . The two prescribed rates, the single detectable first response, and the restricted deadline window specify the model for this exercise.

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace EmulationResponseTimes
theorem unique_deadline_in_window (slow fast lo hi : ℝ)
    (hs : 0 < slow) (hf : slow < fast) (hlo : 0 ≤ lo) (hwindow : lo ≤ hi) :
    let peak := Real.log (fast / slow) / (fast - slow)
    let chosen := max lo (min hi peak)
    let gap (t : ℝ) := Real.exp (-slow * t) - Real.exp (-fast * t)
    lo ≤ chosen ∧ chosen ≤ hi ∧
      ∀ t : ℝ, lo ≤ t → t ≤ hi →
        gap t ≤ gap chosen ∧ (gap t = gap chosen ↔ t = chosen) := by sorry
end EmulationResponseTimes
