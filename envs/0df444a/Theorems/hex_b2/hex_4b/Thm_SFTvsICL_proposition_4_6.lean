-- Prove2me | Theorems.hex_b2.hex_4b.Thm_SFTvsICL_proposition_4_6
-- name    : SFTvsICL.proposition_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:05.231062+00:00
-- url     : https://prove2.me/theorems/b24ba442-5ca2-587a-ab75-d9a6d84c10e7
-- title:
--   Proposition 4.6 — effect of the SFT resource rate on R*: increase then decrease, or monotone decrease
-- statement:
--   Consider the homogeneous game with errors (4.2), $\alpha=1$, $h(R)=R^2$, a feasible type and $p>0$. There is a threshold $R^*_{\rm ICL}$, depending on the other model parameters, such that for every $R_{\rm ICL}>0$:
--   1. if $R_{\rm ICL}<R^*_{\rm ICL}$, then as $R_{\rm SFT}$ increases from $R_{\rm ICL}$ to $\infty$, the equilibrium congestion level $R^*$ first increases (and is not constant) and then decreases (and is not constant);
--   2. if $R_{\rm ICL}\ge R^*_{\rm ICL}$, then $R^*$ decreases monotonically as $R_{\rm SFT}$ increases from $R_{\rm ICL}$ to $\infty$.
--
--   Differences from the source:
--   - reading: 'as R_SFT increases from R_ICL to ∞, R* first increases and then decreases' / 'decreases monotonically'; R*_ICL depends on σ̃, d, r, σ̄, m, π, τ and s → case 1: some R̂ > R_ICL with R* increasing and not constant on (R_ICL, R̂] and decreasing and not constant on [R̂, ∞); case 2: R* decreasing on (R_ICL, ∞); the threshold exists for every type and price p > 0 (it may depend on p); reason: the two phases must be genuine to differ from case 2; the proof's threshold inequality (pp. 63–64) contains p, and s is not a parameter of (4.2)
--   - reading: 'the equilibrium congestion level R*' as a function of a parameter, 'increasing' in the weak sense of p. 19 → IsEqCong: R is the congestion level of some equilibrium; EqIncreasingOn/EqDecreasingOn compare every pair of equilibrium levels (weakly); reason: R* is unique (Theorem 4.1's uniqueness argument), so this is the paper's function R*; no existence or closed form is assumed
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition 4.6, p. 21

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set
open scoped NNReal

/-- **Proposition 4.6** (arXiv:2607.14371v1, p. 21). Homogeneous game (errors (4.2), `α = 1`,
`h(R) = R²`). There is a threshold `R*_ICL`, depending on the other model parameters, such that, as
`R_SFT` increases from `R_ICL` to `∞`:
1. if `R_ICL < R*_ICL`, the equilibrium congestion `R*` first increases and then decreases: there is
   `R̂ > R_ICL` with `R*` increasing and not constant on `(R_ICL, R̂]` and decreasing and not
   constant on `[R̂, ∞)`;
2. if `R_ICL ≥ R*_ICL`, `R*` decreases monotonically on `(R_ICL, ∞)`. -/
theorem proposition_4_6 (t : UserType) (ht : IsFeasibleType t) (p : ℝ) (hp : 0 < p) :
    ∃ Rth : ℝ, ∀ RI : ℝ, 0 < RI →
      (RI < Rth → ∃ Rh : ℝ, RI < Rh ∧
        EqIncreasingOn (fun x R => IsEqCong t RI x p R) (Ioc RI Rh) ∧
        EqNonconstantOn (fun x R => IsEqCong t RI x p R) (Ioc RI Rh) ∧
        EqDecreasingOn (fun x R => IsEqCong t RI x p R) (Ici Rh) ∧
        EqNonconstantOn (fun x R => IsEqCong t RI x p R) (Ici Rh)) ∧
      (Rth ≤ RI → EqDecreasingOn (fun x R => IsEqCong t RI x p R) (Ioi RI)) := by sorry

end SFTvsICL
