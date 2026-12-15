-- Prove2me | Theorems.hex_79.hex_f7.Thm_XYSort_potential
-- name    : XYSort.potential
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:40:40.893412+00:00
-- url     : https://prove2.me/theorems/79f71e42-5c04-5c9c-8cd6-5fd4131e36dd
-- title:
--   Appendix A.2 — Logarithmic progress
-- statement:
--   Under the energy bounds and the rounding and step-size conditions, an update increases the sum of logarithms by at least $\eta m/(32H)$.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace XYSort
theorem potential {m : ℕ} (hm : 0 < m) (H η : ℝ) (hH : 1 ≤ H)
    (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (r u : Fin m → ℝ)
    (h6 : ∑ i, (r i)^2 ≤ (m : ℝ))
    (h7 : ∑ i, (r i)^2 ≤ ∑ i, r i)
    (hround : ∀ i, 0 ≤ r i - u i ∧ r i - u i ≤ 1 / (1000 * H))
    (hupdate : (m : ℝ) / (2 * H) <
      ((Finset.univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    η * m / (32 * H) ≤ ∑ i, Real.log (1 + η * u i) := by sorry
end XYSort
