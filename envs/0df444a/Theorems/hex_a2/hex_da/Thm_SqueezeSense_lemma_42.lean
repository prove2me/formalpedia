-- Prove2me | Theorems.hex_a2.hex_da.Thm_SqueezeSense_lemma_42
-- name    : SqueezeSense.lemma_42
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:35.867303+00:00
-- url     : https://prove2.me/theorems/a2da95f4-3f5b-5225-aa7c-be672f050a10
-- title:
--   Lemma 42 — $L^1$ bound on $B_r$ for large $r$
-- statement:
--   Let $z\ge1$, $r\ge2$ an integer and $v_1,\dots,v_r\in\mathbb R^2$ with $\|v_j\|_2\le1$, and let
--   $$B_r(y)=\mathbb E_{\eta,b}(-1)^{|\eta|}\,\mathcal N\Big[\sum_{j=1}^r(-1)^{\eta_j}b_jv_j,\frac{\mathbb 1_2}{10z^2}\Big](y)\qquad\text{(H108)},$$
--   $\eta$ uniform on $\{0,1\}^r$, $b_j$ i.i.d. uniform on $[1/2,3/2]$. Then $\|B_r\|_1\le3zr(0.91)^r+e^{-r^2/2}$.
--
--   Differences from the source:
--   - encoding: ‖·‖₁ on ℝ² → Mathlib eLpNorm with p = 1 for Lebesgue measure on ℝ² (values in ℝ≥0∞); reason: same norm
-- source:
--   arXiv:2609.38678v1, Lemma 42, p. 89

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 42: for `z ≥ 1`, an integer `r ≥ 2` and `v_1, …, v_r ∈ ℝ²` with `‖v_j‖₂ ≤ 1`, the
function `B_r` of (H108) satisfies `‖B_r‖₁ ≤ 3 z r (0.91)^r + e^{-r²/2}`. -/
theorem lemma_42 (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (w : Fin r → E2) (hw' : ∀ j, ‖w j‖ ≤ 1) (hr : 2 ≤ r) :
    eLpNorm (Br z r w) 1 volume ≤
      ENNReal.ofReal (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) := by sorry

end SqueezeSense
