-- Prove2me | Theorems.hex_c6.hex_49.Thm_SelectionBiasReg_proposition_5_13
-- name    : SelectionBiasReg.proposition_5_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:55.026126+00:00
-- url     : https://prove2.me/theorems/c6494ec3-06c7-52c7-9d48-b0f7615f3726
-- title:
--   Proposition 5.13 — each regime of the extended Roy model is an instance of Definition 4
-- statement:
--   In the extended Roy model ($Y_d^\star=f_d^\star(X)+\xi_d$, $(\xi_1,\xi_0)\perp X$, choice $D$), take regime 1 with $Y(1)=Y$ if $D=1$ and $\emptyset$ otherwise. Then $(X,Y(1))$ has the censored law $C_{f_1^\star,s_1^\star,D_X,Q_1^\star}$, where $s_1^\star(x,y)=\Pr(D=1\mid X=x,Y_1^\star=y)$. The analogous statement for regime 0 holds too. Both regimes are stated.
--
--   Differences from the source:
--   - generalization: $D=\arg\max_dU_d(X,Y^\star_d,\eta_d)$ and $X\subseteq\mathbb R^d$ → an arbitrary measurable choice event and any measurable covariate space; reason: the reduction uses only that $D\in\{0,1\}$; specializes to the Roy choice rule
--   - reading: $s^\star_1$ the conditional probability → the conclusion for every measurable $[0,1]$-valued version; reason: conditional probabilities are a.e.-defined
--   - encoding: ``is an instance of Definition 4'' → equality of the law of $(X,Y(1))$ with the censored law; reason: the meaning of the reduction
--   - encoding: outcome space $\mathbb R\cup\{\emptyset\}$ → `Option ℝ` (`none` $=\emptyset$); reason: Lean convention; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Proposition 5.13, p. 37

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Proposition 5.13 (Extended Roy reduces to sample-selection regression)** (Kher, Lee,
Mehrotra and Zampetakis, arXiv:2609.38608v1, Proposition 5.13, p. 37). Consider the extended Roy
model of Definition 9: `Y⋆₁ = f⋆₁(X) + ξ₁`, `Y⋆₀ = f⋆₀(X) + ξ₀` with `(ξ₁, ξ₀) ⊥ X`, a choice
`D ∈ {0, 1}`, and observed `(X, D, Y = Y⋆_D)`. Define `Y(1) := Y` if `D = 1` and `Y(1) := ∅`
otherwise. Then `(X, Y(1))` is an instance of Definition 4 with regression function `f⋆₁`,
covariate law `D_X` (the law of `X`), noise law `Q⋆₁` (the law of `ξ₁`) and selection function
`s⋆₁(x, y) := Pr(D = 1 | X = x, Y⋆₁ = y)`. An analogous statement holds for regime 0.

**Formalization Note.**
* Both regimes are stated: regime 0 uses `Y(0) := Y` if `D = 0` and `∅` otherwise, the law of `ξ₀`
  and `s⋆₀(x, y) := Pr(D = 0 | X = x, Y⋆₀ = y)`.
* "Instance of Definition 4" is the equality of the law of `(X, Y(1))` with the censored law
  `C_{f⋆₁, s⋆₁, D_X, Q⋆₁}`, for every measurable `[0, 1]`-valued version `s⋆₁` of the conditional
  probability (and likewise for regime 0). Noise laws are arbitrary (no density is needed).
* Generalization: the choice `D` is an arbitrary event `{D = 1}` (the paper's
  `D = argmax_d U_d(X, Y⋆_d, η_d)` is one such event, ties included), and the covariate space is any
  measurable space (the paper's `X ⊆ ℝ^d` is a special case). -/
theorem proposition_5_13 {Xsp Ω : Type*} [MeasurableSpace Xsp] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Xsp) (ξ₁ ξ₀ : Ω → ℝ) (Dsel : Set Ω)
    (f₁ f₀ : Xsp → ℝ) (hX : Measurable X) (hξ₁ : Measurable ξ₁) (hξ₀ : Measurable ξ₀)
    (hD : MeasurableSet Dsel) (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (hind : IndepFun X (fun ω => (ξ₁ ω, ξ₀ ω)) P)
    (s₁ s₀ : Xsp → ℝ → ℝ) (hs₁ : IsSelector s₁) (hs₀ : IsSelector s₀)
    (hv₁ : IsCondProbVersion P Dsel (fun ω => (X ω, f₁ (X ω) + ξ₁ ω)) (fun v => s₁ v.1 v.2))
    (hv₀ : IsCondProbVersion P Dselᶜ (fun ω => (X ω, f₀ (X ω) + ξ₀ ω)) (fun v => s₀ v.1 v.2)) :
    P.map (censorOn Dsel X (fun ω => f₁ (X ω) + ξ₁ ω)) =
        censoredLaw f₁ s₁ (P.map X) (P.map ξ₁) ∧
      P.map (censorOn Dselᶜ X (fun ω => f₀ (X ω) + ξ₀ ω)) =
        censoredLaw f₀ s₀ (P.map X) (P.map ξ₀) := by sorry

end SelectionBiasReg
