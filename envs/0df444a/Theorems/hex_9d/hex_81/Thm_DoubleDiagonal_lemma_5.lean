-- Prove2me | Theorems.hex_9d.hex_81.Thm_DoubleDiagonal_lemma_5
-- name    : DoubleDiagonal.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:16.952779+00:00
-- url     : https://prove2.me/theorems/9d81f46b-0f9f-5dbb-a589-78372c240b3a
-- title:
--   Lemma 5 — derivative of the GTE at ε = 0
-- statement:
--   Under Assumption 2, for every $a>0$, $GTE(\varepsilon)$ of (27) has derivative $\frac{4a^{3/2}}{\sqrt{a+4}\,(\sqrt a\sqrt{a+4}+a)^2}$ at $\varepsilon=0$ (within $\varepsilon\ge0$), and this value is positive (28).
--
--   Differences from the source:
--   - reading: derivative d/dε at ε = 0 → derivative within ε ≥ 0 (HasDerivWithinAt … (Set.Ici 0) 0); reason: Assumption 2(iv) restricts the treatment size to ε ≥ 0, so the derivative at 0 is one-sided
--   - reading: the steady-state inventory ŝ of the single-type market → a chosen s ∈ [0, 1] solving the balance equation (globalSteadyState); reason: the steady state (4) in the physical range; the statement proves that it equals the closed form, so the choice is immaterial
-- source:
--   arXiv:2610.41294v1, Lemma 5, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal

namespace DoubleDiagonal

/-- Lemma 5 (arXiv:2610.41294v1, p. 10).  Under Assumption 2, the true treatment effect
`GTE(ε)` of (27) has derivative `4 a^{3/2} / (√(a + 4) (√a √(a + 4) + a)²)` at `ε = 0` (from
the right, as `ε ≥ 0`), and this derivative is positive for every `a > 0` (28). -/
theorem lemma_5 (a : ℝ) (ha : 0 < a) :
    HasDerivWithinAt (fun ε => gteEps a ε)
      (4 * a ^ ((3 : ℝ) / 2) /
        (Real.sqrt (a + 4) * (Real.sqrt a * Real.sqrt (a + 4) + a) ^ 2)) (Set.Ici 0) 0 ∧
    0 < 4 * a ^ ((3 : ℝ) / 2) /
        (Real.sqrt (a + 4) * (Real.sqrt a * Real.sqrt (a + 4) + a) ^ 2) := by sorry

end DoubleDiagonal
