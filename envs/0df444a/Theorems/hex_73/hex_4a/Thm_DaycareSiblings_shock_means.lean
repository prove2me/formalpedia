-- Prove2me | Theorems.hex_73.hex_4a.Thm_DaycareSiblings_shock_means
-- name    : DaycareSiblings.shock_means
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:19.132598+00:00
-- url     : https://prove2.me/theorems/734a903a-5cef-53fa-a8cc-c19d00858659
-- title:
--   Appendix D, footnote 25 — binary logit probability and conditional means of Gumbel shocks given a reported ordering
-- statement:
--   Fix $\nu_f$, so the systematic utilities $V_\delta$ are constants, and let the tuple shocks be i.i.d. unit-scale Type I extreme value. Let $\delta^{\rm After}\ne\delta^{\rm Before}$ and let $R$ be the reported ordering $\delta^{\rm After}\succ_f\delta^{\rm Before}$, i.e. $V_{\rm Before}+\varepsilon_{\rm Before}<V_{\rm After}+\varepsilon_{\rm After}$. Then:
--   - $\mathbb E[\varepsilon_\delta]=\gamma_E$, the Euler–Mascheroni constant, for every tuple $\delta$;
--   - $\Pr(R)=p:=\exp V_{\rm After}/(\exp V_{\rm After}+\exp V_{\rm Before})$;
--   - $\mathbb E[\varepsilon_{\rm After}\mid R]=\gamma_E-\log p$;
--   - $\mathbb E[\varepsilon_{\rm Before}\mid R]=\gamma_E+\frac{1-p}{p}\log(1-p)$;
--   - $\mathbb E[\varepsilon_\delta\mid R]=\gamma_E$ for every tuple $\delta\notin\{\delta^{\rm After},\delta^{\rm Before}\}$.
--
--   Differences from the source:
--   - reading: conditional on ν_f (draw m), with V_{f,δ}(ν_f^{(m)}; ϑ̂) → constants V : T → ℝ and a probability measure P under which the shocks are i.i.d. standard Gumbel; reason: the shocks are independent of ν_f, so fixing ν_f leaves their law unchanged and makes V constant
--   - generalization: the values V_{f,δ}(ν_f^{(m)}; ϑ̂) produced by equation (1) → arbitrary reals V_δ; reason: the identities hold for every vector of systematic utilities
--   - reading: δ^{After} and δ^{Before} two assignments, the third case δ^r ∉ {δ^{After}, δ^{Before}} → a ≠ b, and the third case for every tuple c ≠ a, c ≠ b; reason: the paper treats coinciding assignments separately (no update, p. 42)
--   - encoding: γ_E, the mean of a unit-scale Type I extreme-value shock; 𝔼[· | event] → Real.eulerMascheroniConstant together with the conjunct ∫ ε_δ dP = γ_E; integrals against the conditioned measure P[|R]; reason: the first conjunct is the paper's identification of γ_E; P[|R] is conditioning on an event of positive probability
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Conditional shock means (Appendix D, footnote 25), p. 41

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility

/-!
# Conditional shock means (Appendix D, footnote 25)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Conditional shock means (Appendix D, footnote 25),
p. 41 (PDF 42), footnote 25 on p. 42: "Conditional on `ν_f`, the probability of the reported ordering is
`Pr(δ^After ≻_f δ^Before | ν_f) = exp{V_{f,δ^After}} / (exp{V_{f,δ^After}} + exp{V_{f,δ^Before}})`.
[…] Write `p_{fm} = Pr(δ^After ≻_f δ^Before | ν_f^{(m)})`. Conditional on draw `m`, the shock entering
welfare under policy `r` has mean `𝔼[ε_{f,δ^r} | δ^After ≻_f δ^Before, ν_f^{(m)}] = γ_E − log p_{fm}` if
`δ^r = δ^After`; `γ_E + ((1 − p_{fm})/p_{fm}) log(1 − p_{fm})` if `δ^r = δ^Before`; `γ_E` if
`δ^r ∉ {δ^After, δ^Before}`, where `γ_E` is the mean of a unit-scale Type I extreme-value shock."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Conditional shock means** (Appendix D, footnote 25, p. 41).

Fix `ν_f` (so the systematic utilities `V_δ` are constants) and let the tuple shocks `(ε_δ)` be i.i.d.
unit-scale Type I extreme value (standard Gumbel) under `P`. Let `a = δ^After ≠ b = δ^Before` and let
`R` be the event `δ^After ≻_f δ^Before`, i.e. `V_b + ε_b < V_a + ε_a`. Then
* `𝔼[ε_δ] = γ_E` (the Euler–Mascheroni constant) for every tuple `δ`;
* `Pr(R) = p := exp V_a / (exp V_a + exp V_b)`;
* `𝔼[ε_a | R] = γ_E − log p`;
* `𝔼[ε_b | R] = γ_E + ((1 − p)/p) log(1 − p)`;
* `𝔼[ε_c | R] = γ_E` for every tuple `c ∉ {a, b}`. -/
theorem shock_means {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : T → Ω → ℝ) (hε : IsIIDStdGumbel P ε) (V : T → ℝ) (a b : T) (hab : a ≠ b) :
    let R : Set Ω := {ω | V b + ε b ω < V a + ε a ω}
    let p : ℝ := Real.exp (V a) / (Real.exp (V a) + Real.exp (V b))
    (∀ δ, ∫ ω, ε δ ω ∂P = Real.eulerMascheroniConstant) ∧
    P R = ENNReal.ofReal p ∧
    ∫ ω, ε a ω ∂(P[|R]) = Real.eulerMascheroniConstant - Real.log p ∧
    ∫ ω, ε b ω ∂(P[|R]) = Real.eulerMascheroniConstant + (1 - p) / p * Real.log (1 - p) ∧
    ∀ c, c ≠ a → c ≠ b → ∫ ω, ε c ω ∂(P[|R]) = Real.eulerMascheroniConstant := by sorry

end DaycareSiblings
