-- Prove2me | Theorems.hex_a0.hex_b5.Thm_SFTvsICL_lemma_d_1
-- name    : SFTvsICL.lemma_d_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:23.076562+00:00
-- url     : https://prove2.me/theorems/a0b589b8-f9cb-5692-aa52-b642900dd641
-- title:
--   Lemma D.1 — uniform bound on best-response resource demand
-- statement:
--   In the game of Theorem 4.1 (errors (4.1), $0<\alpha\le1$, compact feasible type space with distribution $T$, $0<R_{\rm ICL}<R_{\rm SFT}$, $p>0$, $h$ regular) there is $\bar R<\infty$ such that $R_a\tilde N\le\bar R$ for all $t\in\mathcal T$, all $R\in[0,\infty)$ and all $(a,\tilde N)\in BR(t,R)$.
--
--   Differences from the source:
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Lemma D.1, p. 47

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Lemma D.1** (arXiv:2607.14371v1, p. 47). In the game of Theorem 4.1 (errors (4.1),
`0 < α ≤ 1`, compact type space, `0 < R_ICL < R_SFT`, `p > 0`, regular `h`), there is `R̄ < ∞` such
that `R_a Ñ ≤ R̄` for every type `t ∈ T`, every congestion level `R ≥ 0` and every best response
`(a, Ñ) ∈ BR(t, R)`. -/
theorem lemma_d_1 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    ∃ Rbar : ℝ, ∀ t ∈ S, ∀ R : ℝ≥0, ∀ x ∈ (game41 α T RI RS p h Set.univ).BR t R,
      rates RI RS x.1 * (x.2 : ℝ) ≤ Rbar := by sorry

end SFTvsICL
