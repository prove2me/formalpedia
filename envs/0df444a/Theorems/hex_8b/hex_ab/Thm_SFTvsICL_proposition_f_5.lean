-- Prove2me | Theorems.hex_8b.hex_ab.Thm_SFTvsICL_proposition_f_5
-- name    : SFTvsICL.proposition_f_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:27.994841+00:00
-- url     : https://prove2.me/theorems/8bab1285-a9c7-5d58-86e6-d7b96b85d5a7
-- title:
--   Proposition F.5 — the equilibrium congestion level R*(p) is continuous in the price
-- statement:
--   In the game with errors (4.1) ($0<\alpha\le1$, compact feasible type space, $0<R_{\rm ICL}<R_{\rm SFT}$, $h$ regular), suppose $R^*(p)$ is an equilibrium congestion level at price $p$ for every $p>0$. Then $p\mapsto R^*(p)$ is continuous on $(0,\infty)$.
--
--   Differences from the source:
--   - reading: 'R*(p) is continuous in p' → every R* : (0, ∞) → ℝ≥0 with R*(p) an equilibrium level at every p > 0 is continuous on (0, ∞); reason: R*(p) is the unique equilibrium level (Theorem 4.1); the price of the model is p > 0 (p. 9)
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition F.5, p. 68

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Proposition F.5** (arXiv:2607.14371v1, p. 68). Under the regularity conditions of `h`, the
equilibrium congestion level `R*(p)` is continuous in `p`: any `R* : (0, ∞) → ℝ≥0` with `R*(p)` an
equilibrium congestion level of the game at price `p`, for every `p > 0`, is continuous on
`(0, ∞)`. -/
theorem proposition_f_5 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) (Rstar : ℝ → ℝ≥0)
    (hR : ∀ p : ℝ, 0 < p → ∃ π : Kernel UserType Action,
      (game41 α T RI RS p h Set.univ).IsEquilibrium π (Rstar p)) :
    ContinuousOn (fun p => (Rstar p : ℝ)) (Set.Ioi 0) := by sorry

end SFTvsICL
