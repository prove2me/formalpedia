-- Prove2me | Theorems.hex_98.hex_ac.Thm_SFTvsICL_theorem_5_2
-- name    : SFTvsICL.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:31.867753+00:00
-- url     : https://prove2.me/theorems/98acae75-7d48-5c71-9b35-ebbb587de7d7
-- title:
--   Theorem 5.2 — the equilibrium congestion level is decreasing in the unit price
-- statement:
--   Consider the game with errors (4.1) ($0<\alpha\le1$), a compact feasible type space with distribution $T$, rates $0<R_{\rm ICL}<R_{\rm SFT}$, and $h$ satisfying the regularity conditions. Let $0<p_1<p_2$. If $(\pi_1,R_1)$ is an equilibrium at price $p_1$ and $(\pi_2,R_2)$ is an equilibrium at price $p_2$, then $R_2\le R_1$, i.e. $R^*(p_2)\le R^*(p_1)$.
--
--   Differences from the source:
--   - reading: 'the unique equilibrium congestion level R*(p)' is decreasing: p₁ < p₂ ⟹ R*(p₂) ≤ R*(p₁) → for 0 < p₁ < p₂, every equilibrium level R₂ at p₂ and every equilibrium level R₁ at p₁ satisfy R₂ ≤ R₁; reason: R*(p) is the unique equilibrium level (Theorem 4.1); its existence is not assumed
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Theorem 5.2, p. 26

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Theorem 5.2** (arXiv:2607.14371v1, p. 26). Under the regularity conditions of `h`, the
equilibrium congestion level `R*(p)` of the game of Section 4 (errors (4.1)) is decreasing in the
unit price: for `0 < p₁ < p₂`, every equilibrium congestion level at `p₂` is at most every
equilibrium congestion level at `p₁`, `R*(p₂) ≤ R*(p₁)`. -/
theorem theorem_5_2 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) (p₁ p₂ : ℝ) (hp₁ : 0 < p₁) (hp : p₁ < p₂)
    (π₁ π₂ : Kernel UserType Action) (R₁ R₂ : ℝ≥0)
    (h₁ : (game41 α T RI RS p₁ h Set.univ).IsEquilibrium π₁ R₁)
    (h₂ : (game41 α T RI RS p₂ h Set.univ).IsEquilibrium π₂ R₂) :
    R₂ ≤ R₁ := by sorry

end SFTvsICL
