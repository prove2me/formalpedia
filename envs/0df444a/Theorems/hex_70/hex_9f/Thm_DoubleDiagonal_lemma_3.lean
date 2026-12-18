-- Prove2me | Theorems.hex_70.hex_9f.Thm_DoubleDiagonal_lemma_3
-- name    : DoubleDiagonal.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:20.467427+00:00
-- url     : https://prove2.me/theorems/709fd4b9-7df3-5508-87c6-4a5d7e747e05
-- title:
--   Lemma 3 — global-control steady state
-- statement:
--   Under Assumption 2, for every $a>0$: the global-control steady state satisfies $1-\hat s_C=\hat s_C/(a+\hat s_C)$ (23); $s_0:=(-a+\sqrt{a^2+4a})/2=(-a+\sqrt a\sqrt{a+4})/2$; $s_0>0$ and $s_0$ solves (23); every $s>0$ solving $1-s=s/(a+s)$ equals $s_0$; and $\hat s_C=s_0$ (24).
--
--   Differences from the source:
--   - reading: the steady-state inventory ŝ of the single-type market → a chosen s ∈ [0, 1] solving the balance equation (globalSteadyState); reason: the steady state (4) in the physical range; the statement proves that it equals the closed form, so the choice is immaterial
-- source:
--   arXiv:2610.41294v1, Lemma 3, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal

namespace DoubleDiagonal

/-- Lemma 3 (arXiv:2610.41294v1, p. 10).  Under Assumption 2, the global-control steady state
`ŝ_C` satisfies `1 − ŝ_C = ŝ_C / (a + ŝ_C)` (23); the unique positive solution of this
equation is `(−a + √(a² + 4a))/2 = (−a + √a √(a + 4))/2` (24), and `ŝ_C` equals it. -/
theorem lemma_3 (a : ℝ) (ha : 0 < a) :
    1 - hatSC a = hatSC a / (a + hatSC a) ∧
    (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 = (-a + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    0 < (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 ∧
    1 - (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 =
      (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 / (a + (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2) ∧
    (∀ s : ℝ, 0 < s → 1 - s = s / (a + s) → s = (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2) ∧
    hatSC a = (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 := by sorry

end DoubleDiagonal
