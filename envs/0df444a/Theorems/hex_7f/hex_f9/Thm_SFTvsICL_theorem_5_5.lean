-- Prove2me | Theorems.hex_7f.hex_f9.Thm_SFTvsICL_theorem_5_5
-- name    : SFTvsICL.theorem_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:26.709373+00:00
-- url     : https://prove2.me/theorems/7ff981c3-55f4-5630-8bad-301b17b845f0
-- title:
--   Theorem 5.5 — choice diversity does not harm profit: R*(p) ≥ R*_ICL(p) and the optimal profit with SFT is at least that of ICL alone
-- statement:
--   Consider the game with errors (4.1) ($0<\alpha\le1$), a compact feasible type space with distribution $T$, rates $0<R_{\rm ICL}<R_{\rm SFT}$ satisfying Assumption 5.4, and a congestion function $h$ satisfying the regularity conditions.
--   1. For every $p>0$, every equilibrium congestion level $R^*(p)$ of the full game (SFT and ICL offered) is at least every equilibrium congestion level $R^*_{\rm ICL}(p)$ of the ICL game (only ICL offered).
--   2. Hence, if $R^*(p)$ and $R^*_{\rm ICL}(p)$ are equilibrium congestion levels of the two games at every $p>0$, then adding SFT cannot reduce optimal profit:
--   $$\sup_{p>0}(p-1)R^*(p)\ \ge\ \sup_{p>0}(p-1)R^*_{\rm ICL}(p)\quad\text{(in }[-\infty,\infty]).$$
--
--   Differences from the source:
--   - reading: R*(p) and R*_ICL(p), the equilibrium congestion levels of the full and the ICL game at price p → part 1: every equilibrium of the full game and every equilibrium of the ICL game at the same p > 0 compare; part 2: for any selections R*(p), R*_ICL(p) of equilibrium levels at every p > 0; reason: the paper's R*(p) are the (unique) equilibrium levels; existence for the ICL game is 'similarly proved as Theorem 4.1' (p. 57) and is not assumed in part 1
--   - encoding: sup_{p>0}(p − 1)R*(p) ≥ sup_{p>0}(p − 1)R*_ICL(p) → suprema over p > 0 in EReal; reason: the suprema may be +∞; EReal avoids the junk value of a real supremum of an unbounded family
--   - encoding: Assumption 5.4: R_SFT ≥ R_ICL · sup_{t∈T}(rβ(t)/(d − r))^{1/α} → for every t ∈ S: σ̄ > 0, r < d and R_ICL(rβ(t)/(d − r))^{1/α} ≤ R_SFT (Assumption54); reason: the supremum is finite only when every term is (d > r, σ̄ > 0), and then the inequality with the supremum is the inequality for every t
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: errors (4.1) with E_SFT(t, Ñ) → +∞ as Ñ ↓ 0 when d > r (pp. 16–17) → EReal-valued errors err41 with E_SFT(t, 0) = ⊤ when r < d (and rζ when r = d, where the term 2(d − r)σ̃²/Ñ^α vanishes); reason: the limit value at Ñ = 0; the errors agree with (4.1) for every Ñ > 0
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
--   - encoding: type space T compact with Borel σ-algebra and distribution T (p. 8) → a compact set S of feasible types and a probability measure T on ℝ⁷ (Borel) with T(Sᶜ) = 0 (IsTypeSpace); reason: the same type distributions; S carries T
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Theorem 5.5, p. 27

import Mathlib
import Definitions.hex_bc.hex_84.Def_SFTvsICL_Model41

namespace SFTvsICL

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Theorem 5.5** (arXiv:2607.14371v1, p. 27). Under the regularity conditions of `h` and
Assumption 5.4 (errors (4.1), `0 < α ≤ 1`):
* for every `p > 0`, the equilibrium congestion of the full game (SFT and ICL offered) is at least
  that of the ICL game (only ICL offered), `R*(p) ≥ R*_ICL(p)` (for any equilibria of the two games);
* hence, for equilibrium congestion levels `R*(p)`, `R*_ICL(p)` of the two games at every `p > 0`,
  `sup_{p>0} (p − 1)R*(p) ≥ sup_{p>0} (p − 1)R*_ICL(p)` (suprema in `EReal`). -/
theorem theorem_5_5 (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (S : Set UserType)
    (T : Measure UserType) (hS : IsTypeSpace S T) (RI RS : ℝ) (hRI : 0 < RI) (hRS : RI < RS)
    (h : ℝ≥0 → ℝ) (hh : IsRegularCongestion h) (h54 : Assumption54 α S RI RS) :
    (∀ p : ℝ, 0 < p → ∀ (π π' : Kernel UserType Action) (R R' : ℝ≥0),
        (game41 α T RI RS p h Set.univ).IsEquilibrium π R →
        (game41 α T RI RS p h {Alg.ICL}).IsEquilibrium π' R' → R' ≤ R) ∧
    (∀ Rfull RICL : ℝ → ℝ≥0,
      (∀ p : ℝ, 0 < p → ∃ π, (game41 α T RI RS p h Set.univ).IsEquilibrium π (Rfull p)) →
      (∀ p : ℝ, 0 < p → ∃ π, (game41 α T RI RS p h {Alg.ICL}).IsEquilibrium π (RICL p)) →
        (⨆ p : Set.Ioi (0 : ℝ), (((p : ℝ) - 1) * (RICL p : ℝ) : EReal)) ≤
          ⨆ p : Set.Ioi (0 : ℝ), (((p : ℝ) - 1) * (Rfull p : ℝ) : EReal)) := by sorry

end SFTvsICL
