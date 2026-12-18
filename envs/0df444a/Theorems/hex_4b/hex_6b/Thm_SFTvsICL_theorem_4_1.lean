-- Prove2me | Theorems.hex_4b.hex_6b.Thm_SFTvsICL_theorem_4_1
-- name    : SFTvsICL.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:33.738293+00:00
-- url     : https://prove2.me/theorems/4b6bafdd-d2fb-5ef7-9ab0-591a7fde1e3a
-- title:
--   Theorem 4.1 — existence and congestion-level uniqueness of equilibrium (corrected: existence needs continuous h)
-- statement:
--   Consider the LLM-Serving Congestion Game of Section 2.2 with the errors (4.1). The data are:
--   * $0<\alpha\le1$;
--   * a compact type space of feasible types $t=(d,r,\bar\sigma,\tilde\sigma,m,\pi,\tau)$ carrying the type distribution $T$;
--   * rates $0<R_{\rm ICL}<R_{\rm SFT}$ and a price $p>0$;
--   * a congestion function $h$ that is non-negative, strictly increasing and unbounded.
--
--   Then:
--   1. **Existence.** If $h$ is moreover continuous, an equilibrium $(\pi^*,R^*)$ (Definition 2.1) exists.
--   2. **Congestion-level uniqueness.** Any two equilibria $(\pi^*_1,R^*_1)$, $(\pi^*_2,R^*_2)$ satisfy $R^*_1=R^*_2$.
--
--   Differences from the source:
--   - correction: existence 'under regularity conditions of h' (non-negative, strictly increasing, unbounded) → existence for h that is moreover continuous (Continuous h → ∃ equilibrium); uniqueness of R* as printed, without continuity; reason: the existence proof uses 'C(t, ·, R) is continuous in R' (p. 48), i.e. continuity of h. Counterexample without it: one type; let R₀ > 0 be the equilibrium level for h(R) = R (positive whenever every best response at R = 0 has positive demand, e.g. small p). Take h(R) = R for R < R₀ and h(R) = R + J for R ≥ R₀. For R < R₀, Lemma D.2 gives demand ≥ R₀ > R. For R ≥ R₀ every best-response demand is ≤ E(t, 0)/(p + R₀ + J) < R₀ ≤ R once J is large. So no R is an equilibrium level. Excluded case: discontinuous h
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Theorem 4.1, p. 16

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Theorem 4.1** (arXiv:2607.14371v1, p. 16), with continuity of `h` added for existence.
Consider the LLM-Serving Congestion Game with errors (4.1) (`0 < α ≤ 1`), a compact type space `S`
of feasible types carrying the type distribution `T`, rates `0 < R_ICL < R_SFT`, price `p > 0` and a
congestion function `h` that is non-negative, strictly increasing and unbounded.
* (Existence) If `h` is moreover continuous, an equilibrium `(π*, R*)` (Definition 2.1) exists.
* (Congestion-level uniqueness) Any two equilibria `(π*₁, R*₁)`, `(π*₂, R*₂)` have `R*₁ = R*₂`. -/
theorem theorem_4_1 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS p : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (hp : 0 < p) (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) :
    (Continuous h → ∃ (π : Kernel UserType Action) (R : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π R) ∧
    (∀ (π₁ π₂ : Kernel UserType Action) (R₁ R₂ : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π₁ R₁ →
        (game41 α T RI RS p h Set.univ).IsEquilibrium π₂ R₂ → R₁ = R₂) := by sorry

end SFTvsICL
