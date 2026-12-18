-- Prove2me | Theorems.hex_c5.hex_c3.Thm_SFTvsICL_proposition_f_1
-- name    : SFTvsICL.proposition_f_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:26.991579+00:00
-- url     : https://prove2.me/theorems/c5c3a725-7be7-5ee7-bb23-c033ea4c2ef2
-- title:
--   Proposition F.1 — comparative statics of R* in π and in r (corrected: explicit case condition, branches as in the proof)
-- statement:
--   Consider the homogeneous game with errors (4.2), $\alpha=1$, $\bar h(R,p)=p+R^2$, $0<R_{\rm ICL}<R_{\rm SFT}$, $p>0$, and a feasible type. Let $R^*$ be the equilibrium congestion level; monotonicity is weak.
--   1. $R^*$ is decreasing in $\pi$ on $(0,\infty)$.
--   2. Assume $2\tau>\zeta$. Let $r^*=\big((\sqrt D-\sqrt{D-(1-E)F})/(1-E)\big)^2$ with $D=R_{\rm SFT}d/R_{\rm ICL}$, $E=\tau/\zeta$ and $F=d$, and let $H^*_{\rm sep}$ be the separator at $r=r^*$ (it exists).
--      * If $p<r^*\zeta^2/(2R_{\rm ICL}\tilde\sigma^2)$ and $\sqrt{2\tilde\sigma^2r^*R_{\rm ICL}/H^*_{\rm sep}}-2\tilde\sigma^2R_{\rm ICL}/\zeta<\sqrt{H^*_{\rm sep}-p}$, then there are thresholds $0<r^*<r^{**}<d$ such that $R^*(r)$ is increasing on $[0,r^*]$ and on $[r^{**},d]$ and decreasing on $[r^*,r^{**}]$.
--      * Otherwise $R^*$ is increasing in $r\in[0,d]$.
--
--   Differences from the source:
--   - correction: part 2: 'If p < r*ζ²/(2R_ICLσ̃²) and r* > 2σ̃²R_ICLτ⁻⁴ζ⁻²[4σ̃⁴R²_ICL(ζ − τ)² + τ²W²p], then R* is increasing in r. Otherwise, there exist thresholds 0 < r* < r** < d …' (W undefined) → if p < r*ζ²/(2R_ICLσ̃²) and √(2σ̃²r*R_ICL/H*_sep) − 2σ̃²R_ICL/ζ < √(H*_sep − p) (H*_sep at r = r*), there exist thresholds 0 < r* < r** < d with the increase–decrease–increase pattern; otherwise R* is increasing in r ∈ [0, d]; reason: W is never defined (pp. 60, 62). The proof (p. 62) shows the non-monotone pattern exactly when H*_sep > H*_ICL at r*, which it states is (F.8), and monotone increase otherwise; Proposition 4.4 (p. 19) agrees ('if p and R_ICL are sufficiently small … thresholds …; otherwise increasing'). The printed branches are reversed. The W-inequality is replaced by the explicit second inequality of (F.8), which the proof says it rephrases. Excluded cases: none
--   - reading: 'R* is increasing in r on [0, r*] ∪ [r**, d]', r ranging from 0 to d → r a real parameter in [0, d] (setR); increasing on [0, r*] and on [r**, d] separately; reason: 'as r ranges from 0 to d' (p. 19); increase on the union would contradict the decrease on [r*, r**]
--   - reading: 'the equilibrium congestion level R*' as a function of a parameter, 'increasing' in the weak sense of p. 19 → IsEqCong: R is the congestion level of some equilibrium; EqIncreasingOn/EqDecreasingOn compare every pair of equilibrium levels (weakly); reason: R* is unique (Theorem 4.1's uniqueness argument), so this is the paper's function R*; no existence or closed form is assumed
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition F.1, p. 60 (full version of Proposition 4.4, p. 19)

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set
open scoped NNReal

/-- **Proposition F.1** (arXiv:2607.14371v1, p. 60; full version of Proposition 4.4, p. 19), part 2
with the case condition stated explicitly and its two branches in the order of the proof (p. 62).
Homogeneous game, errors (4.2), `α = 1`, `h̄(R, p) = p + R²`, `R_SFT > R_ICL`; `R*` is the
equilibrium congestion level, monotonicity is weak (p. 19).
1. `R*` is decreasing in `π` (on `π > 0`).
2. Assume `2τ > ζ`, and let `r* = ((√D − √(D − (1 − E)F))/(1 − E))²` with `D = R_SFT d/R_ICL`,
   `E = τ/ζ`, `F = d`; `H*_sep` denotes the separator at `r = r*`. If
   `p < r*ζ²/(2R_ICLσ̃²)` and `√(2σ̃²r*R_ICL/H*_sep) − 2σ̃²R_ICL/ζ < √(H*_sep − p)` (i.e.
   `H*_sep > H*_ICL` at `r*`, (F.8)), there are thresholds `0 < r* < r** < d` such that `R*(r)` is
   increasing in `r` on `[0, r*]` and on `[r**, d]` and decreasing on `[r*, r**]`; otherwise `R*` is
   increasing in `r ∈ [0, d]`. -/
theorem proposition_f_1 (t : UserType) (ht : IsFeasibleType t) (RI RS p : ℝ) (hRI : 0 < RI)
    (hRS : RI < RS) (hp : 0 < p) :
    EqDecreasingOn (fun x R => IsEqCong (t.setPiv x) RI RS p R) (Ioi 0) ∧
    (t.zeta < 2 * t.tau →
      let E : ℝ → ℝ≥0 → Prop := fun x R => IsEqCong (t.setR x) RI RS p R
      let rs : ℝ := ((Real.sqrt (RS * t.d / RI) -
          Real.sqrt (RS * t.d / RI - (1 - t.tau / t.zeta) * t.d)) / (1 - t.tau / t.zeta)) ^ 2
      ∃ Hs : ℝ, IsSepRoot (t.setR rs) RI RS Hs ∧
        ((p < rs * t.zeta ^ 2 / (2 * RI * t.sigt ^ 2) ∧
            Real.sqrt (2 * t.sigt ^ 2 * rs * RI / Hs) - 2 * t.sigt ^ 2 * RI / t.zeta <
              Real.sqrt (Hs - p)) →
          0 < rs ∧ ∃ rss : ℝ, rs < rss ∧ rss < t.d ∧ EqIncreasingOn E (Icc 0 rs) ∧
            EqIncreasingOn E (Icc rss t.d) ∧ EqDecreasingOn E (Icc rs rss)) ∧
        (¬ (p < rs * t.zeta ^ 2 / (2 * RI * t.sigt ^ 2) ∧
            Real.sqrt (2 * t.sigt ^ 2 * rs * RI / Hs) - 2 * t.sigt ^ 2 * RI / t.zeta <
              Real.sqrt (Hs - p)) →
          EqIncreasingOn E (Icc 0 t.d))) := by sorry

end SFTvsICL
