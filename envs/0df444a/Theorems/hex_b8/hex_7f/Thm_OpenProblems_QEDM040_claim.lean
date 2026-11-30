-- Prove2me | Theorems.hex_b8.hex_7f.Thm_OpenProblems_QEDM040_claim
-- name    : OpenProblems.QEDM040.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:45:36.32167+00:00
-- url     : https://prove2.me/theorems/b87f6070-9fd9-4404-888c-4196b3f24dc0
-- title:
--   Optimal dimension dependence in the smoothed complexity of the simplex method
-- statement:
--   Model: rows (ā_i, b̄_i) ∈ ℝ^{d+1}, i ≤ n, of Euclidean norm ≤ 1, each perturbed by independent N(0, σ² I), giving P = {x : ⟨a_i,x⟩ ≤ b_i}. Let diam(P) be the combinatorial diameter of its vertex-edge graph. Known (Bach–Huiberts): E[diam] = Ω(σ^{-1/2} d^{1/2} (ln 4/σ)^{-1/4}) at n = ⌊(4/σ)^d⌋, and a simplex method with O(σ^{-1/2} d^{11/4} log^{7/4} n) pivots exists. Claim: there are b > 1/2, c > 0 and K such that for all large d and all 0 < σ ≤ 1/d, some n ≤ (4/σ)^{Kd} and some unperturbed rows of norm ≤ 1 give E[diam(P)] ≥ c σ^{-1/2} d^b (log 4/σ)^{-K}. (The companion algorithmic question, whether a polynomial-time-per-pivot rule with Phase I achieves O(σ^{-1/2} d^a (log n)^{O(1)}) for some a < 11/4, has no canonical formal model and is not part of Claim.)
-- source:
--   QED open problem QED-M040, https://floration.github.io/QED/#QED-M040

import Mathlib
import Definitions.hex_d0.hex_ca.Def_QED_M040

namespace OpenProblems.QEDM040
theorem claim : Claim := by sorry
end OpenProblems.QEDM040
