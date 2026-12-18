-- Prove2me | Theorems.hex_9f.hex_de.Thm_DoubleDiagonal_lemma_4
-- name    : DoubleDiagonal.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:28.037768+00:00
-- url     : https://prove2.me/theorems/9fde9d69-a72f-558d-b655-f12766e36d94
-- title:
--   Lemma 4 — global-treatment steady state
-- statement:
--   Under Assumption 2, for every $a>0$ and $\varepsilon\ge0$: the global-treatment steady state satisfies $1-\hat s_T=(1+\varepsilon)\hat s_T/(a+(1+\varepsilon)\hat s_T)$ (25); $s_0:=(-a+\sqrt{a^2+4a(1+\varepsilon)})/(2(1+\varepsilon))=(-a+\sqrt a\sqrt{a+4(1+\varepsilon)})/(2(1+\varepsilon))$; $s_0>0$ and $s_0$ solves (25); every $s>0$ solving (25) equals $s_0$; and $\hat s_T=s_0$ (26).
--
--   Differences from the source:
--   - reading: the steady-state inventory ŝ of the single-type market → a chosen s ∈ [0, 1] solving the balance equation (globalSteadyState); reason: the steady state (4) in the physical range; the statement proves that it equals the closed form, so the choice is immaterial
-- source:
--   arXiv:2610.41294v1, Lemma 4, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal

namespace DoubleDiagonal

/-- Lemma 4 (arXiv:2610.41294v1, p. 10).  Under Assumption 2, for a treatment size `ε ≥ 0`,
the global-treatment steady state `ŝ_T` satisfies `1 − ŝ_T = (1+ε) ŝ_T / (a + (1+ε) ŝ_T)` (25);
the unique positive solution of this equation is
`(−a + √(a² + 4a(1+ε)))/(2(1+ε)) = (−a + √a √(a + 4(1+ε)))/(2(1+ε))` (26), and `ŝ_T` equals
it. -/
theorem lemma_4 (a ε : ℝ) (ha : 0 < a) (hε : 0 ≤ ε) :
    1 - hatST a ε = (1 + ε) * hatST a ε / (a + (1 + ε) * hatST a ε) ∧
    (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (-a + Real.sqrt a * Real.sqrt (a + 4 * (1 + ε))) / (2 * (1 + ε)) ∧
    0 < (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) ∧
    1 - (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) /
        (a + (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)))) ∧
    (∀ s : ℝ, 0 < s → 1 - s = (1 + ε) * s / (a + (1 + ε) * s) →
      s = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) ∧
    hatST a ε = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) := by sorry

end DoubleDiagonal
