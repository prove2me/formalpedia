-- Prove2me | Theorems.hex_8d.hex_cf.Thm_MeasSmoothPA_lemma_13
-- name    : MeasSmoothPA.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:08.208609+00:00
-- url     : https://prove2.me/theorems/8dcf67bc-f084-554b-80cb-462c691ca86f
-- title:
--   Lemma 13 — $\|H\|_1\le\|H\|_\sigma\sqrt{\operatorname{Tr}\sigma}$ (86)
-- statement:
--   **Lemma 13** ([TKR+10]). For any operator $\sigma\ge0$ and any Hermitian operator $H$,
--   $$\|H\|_1\le\|H\|_\sigma\sqrt{\operatorname{Tr}\sigma}.\tag{86}$$
--
--   **Formalization Note** Stated in $[0,\infty]$ under the hypothesis $\|H\|_\sigma<\infty$.
--
--   Differences from the source:
--   - encoding: the inequality for every Hermitian H, read as trivial when H ∉ ran 𝒥_σ (right side +∞, proof on p. 24) → hypothesis ‖H‖_σ ≠ ∞; reason: the excluded case is exactly where the paper's right side is +∞; without the hypothesis ℝ≥0∞ would give ∞ · 0 = 0 at σ = 0, H ≠ 0, a false claim the paper does not make
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 13, p. 24

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 13** ([TKR+10]; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 13, p. 24). For any operator
`σ ≥ 0` and any Hermitian operator `H`, `‖H‖₁ ≤ ‖H‖_σ √(Tr σ)` (86). The right-hand side is `+∞`
when `H ∉ ran 𝒥_σ` (where the inequality is trivial, p. 24); the statement is for `‖H‖_σ < ∞`, so that
`∞ · 0` (at `σ = 0`) never arises in `ℝ≥0∞`. -/
theorem lemma_13 {d : Type*} [Fintype d] [DecidableEq d] (σ H : Matrix d d ℂ)
    (hσ : σ.PosSemidef) (hH : H.IsHermitian) (hfin : buresNorm σ H ≠ ⊤) :
    ENNReal.ofReal (traceNorm H) ≤
      buresNorm σ H * ENNReal.ofReal (Real.sqrt σ.trace.re) := by sorry

end MeasSmoothPA
