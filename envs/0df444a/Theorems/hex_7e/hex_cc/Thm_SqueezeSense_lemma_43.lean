-- Prove2me | Theorems.hex_7e.hex_cc.Thm_SqueezeSense_lemma_43
-- name    : SqueezeSense.lemma_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:35.991808+00:00
-- url     : https://prove2.me/theorems/7ecc2a15-fef5-5922-9014-863648ab969f
-- title:
--   Lemma 43 — $L^1$ bound on $B_r$ for every $r\ge1$
-- statement:
--   With $B_r$ as in (H108), $z\ge1$, $r\ge1$ and $\|v_j\|_2\le1$,
--   $$\|B_r\|_1\le\exp\Big(-\tfrac16e^{-45z^2/2}\Big).$$
--
--   Differences from the source:
--   - encoding: ‖·‖₁ on ℝ² → Mathlib eLpNorm with p = 1 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norm
-- source:
--   arXiv:2609.38678v1, Lemma 43, p. 90

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 43: for `z ≥ 1`, an integer `r ≥ 1` and `v_j ∈ ℝ²` with `‖v_j‖₂ ≤ 1`,
`‖B_r‖₁ ≤ exp(-(1/6) e^{-45z²/2})`. -/
theorem lemma_43 (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) (hr : 1 ≤ r) :
    eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2))) := by sorry

end SqueezeSense
