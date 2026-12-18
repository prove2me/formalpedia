-- Prove2me | Theorems.hex_53.hex_db.Thm_SelectionBiasReg_theorem_E_5
-- name    : SelectionBiasReg.theorem_E_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:24.073112+00:00
-- url     : https://prove2.me/theorems/53dbb5ad-0448-57c0-b3e6-0cfdc532a27d
-- title:
--   Theorem E.5 — population bias of the IPW target under a misspecified selection function
-- statement:
--   Let $\hat s$ satisfy Assumption 9, $E[(s/\hat s-1)^2]^{1/2}\le\varepsilon$, and assume $\varepsilon E[\|X\|_2^4]^{1/2}<\lambda_{\min}(E[XX^\top])$. Then $\|\beta_{\hat s}-\beta^\star\|_2\le\varepsilon E[\|X\xi\|_2^2]^{1/2}/(\lambda_{\min}(E[XX^\top])-\varepsilon E[\|X\|_2^4]^{1/2})$.
--
--   Differences from the source:
--   - generalization: standing Assumption 6 (overlap) → not required; reason: the population argument does not use it; specializes to the paper's setting
--   - encoding: moments $E\|X\|^4$, $E\|X\xi\|^2$, $E(s/\hat s-1)^2$ → extended-nonnegative integrals, compared in $[0,\infty]$; reason: no infinite moment read as $0$
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem E.5, p. 68

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_55.hex_56.Def_SelectionBiasReg_IV
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem E.5 (Population OLS Bias under Misspecified Selection Function)** (Kher, Lee,
Mehrotra and Zampetakis, arXiv:2609.38608v1, Theorem E.5, p. 68). Let `β⋆` be the target (23) and
`β_ŝ = A_ŝ⁻¹ E[r(X, Y) X Y]`, `r = s/ŝ`, `A_ŝ = E[r(X, Y) XX⊤]`, the misspecified population target,
for an estimate `ŝ : X × ℝ → (0, 1]` with `E[(s(X, Y)/ŝ(X, Y) − 1)²]^{1/2} ≤ ε` (Assumption 9).
Assume `ε E[‖X‖₂⁴]^{1/2} < λ_min(E[XX⊤])`. Then
`‖β_ŝ − β⋆‖₂ ≤ ε E[‖Xξ‖₂²]^{1/2} / (λ_min(E[XX⊤]) − ε E[‖X‖₂⁴]^{1/2})`.

**Formalization Note.**
* The moments `E[‖X‖⁴]`, `E[‖Xξ‖²]` and `E[(s/ŝ − 1)²]` are extended-nonnegative integrals, and the
  hypothesis and conclusion are compared in `ℝ≥0∞`, so no moment is read as `0` when infinite.
* Hypotheses: `X ⊥ ξ`, `Y = X⊤β⋆ + ξ`, the true selection function `s` (jointly measurable,
  `[0, 1]`-valued), standing Assumptions 4 and 5, `ŝ` measurable with values in `(0, 1]`, and
  Assumption 9 with `ε ≥ 0`. The standing overlap Assumption 6 is not used by this population
  statement and is not required (a generalization; Remark E.6 is the variant that uses it). -/
theorem theorem_E_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (ξ : Ω → ℝ) (s sh : Rd d → ℝ → ℝ) (β : Rd d) (ε : ℝ)
    (hX : Measurable X) (hξ : Measurable ξ) (hind : IndepFun X ξ P) (hs : IsSelector s)
    (h4 : Assumption4 P ξ) (h5 : Assumption5 P X)
    (hsh : Measurable (Function.uncurry sh)) (hsh01 : ∀ x y, sh x y ∈ Set.Ioc (0 : ℝ) 1)
    (hε : 0 ≤ ε)
    (h9 : ∫⁻ ω, ENNReal.ofReal ((s (X ω) (ipwY β X ξ ω) / sh (X ω) (ipwY β X ξ ω) - 1) ^ 2) ∂P
      ≤ ENNReal.ofReal (ε ^ 2))
    (hgap : ENNReal.ofReal ε * (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 4) ∂P) ^ (1 / 2 : ℝ) <
      ENNReal.ofReal (lamMin (secondMoment P X))) :
    ENNReal.ofReal ‖betaMis P s sh β X ξ - β‖ ≤
      ENNReal.ofReal ε * (∫⁻ ω, ENNReal.ofReal (‖ξ ω • X ω‖ ^ 2) ∂P) ^ (1 / 2 : ℝ) /
        (ENNReal.ofReal (lamMin (secondMoment P X)) -
          ENNReal.ofReal ε * (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 4) ∂P) ^ (1 / 2 : ℝ)) := by sorry

end SelectionBiasReg
