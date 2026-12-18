-- Prove2me | Theorems.hex_8f.hex_f9.Thm_SFTvsICL_theorem_4_3
-- name    : SFTvsICL.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:12.64771+00:00
-- url     : https://prove2.me/theorems/8ff9b1c4-42bc-53b9-8572-07f4918a5d17
-- title:
--   Theorem 4.3 — equilibrium with homogeneous users (corrected: H*_sep and part 4 need r < d)
-- statement:
--   Consider the game with errors (4.2), $\alpha=1$, $h(x)=x^2$, rates $0<R_{\rm ICL}<R_{\rm SFT}$, price $p>0$, and one feasible type with $T(t)=1$.
--   1. $R_{\rm SFT}N_{\rm SFT}(H)>R_{\rm ICL}N_{\rm ICL}(H)$ for every $H>0$ and all minimizers.
--   2. The fixed points $H^*_{\rm SFT}$ and $H^*_{\rm ICL}$ exist and are unique, and $H^*_{\rm SFT}>H^*_{\rm ICL}\ge p$.
--   3. $\psi=\Phi_{\rm SFT}-\Phi_{\rm ICL}$ is strictly increasing on $(0,\infty)$. If $r<d$, it has a unique root $H^*_{\rm sep}>0$.
--   4. Suppose $r<d$, and let $H^*=\max\{H^*_{\rm ICL},\min\{H^*_{\rm sep},H^*_{\rm SFT}\}\}$ and
--   $$\lambda=\frac{\sqrt{H^*-p}-R_{\rm ICL}N_{\rm ICL}(H^*)}{R_{\rm SFT}N_{\rm SFT}(H^*)-R_{\rm ICL}N_{\rm ICL}(H^*)}.$$
--      The game has an equilibrium with $R^*=\sqrt{H^*-p}$ that plays $(\mathrm{SFT},N_{\rm SFT}(H^*))$ with probability $\lambda$ and $(\mathrm{ICL},N_{\rm ICL}(H^*))$ with probability $1-\lambda$. Every equilibrium has this $R^*$ and these probabilities.
--
--   Differences from the source:
--   - correction: part 3: ψ has a unique root H*_sep > 0; part 4 uses H*_sep → parts 3 (the root) and 4 are stated under r < d; part 3's strict monotonicity and parts 1–2 for all r ≤ d; reason: the proof's ψ(0) < 0 (p. 51) needs (d − r)τ > 0. At d = r, Φ_ICL(H) < 2√(2σ̃²dR_SFT H) = Φ_SFT(H) for every H > 0 (both regimes of Proposition D.3, using R_ICL < R_SFT), so ψ > 0 on (0, ∞) and H*_sep does not exist. Excluded case: d = r
--   - encoding: part 1 'for all H ≥ 0' → for all H > 0; reason: at H = 0 the cost has no minimizer (N_SFT(0) = ∞), so the claim is undefined there
--   - reading: part 4 'the equilibrium (π*, R*) is specified … as follows' → an equilibrium with R* = √(H* − p) and the displayed probabilities on (SFT, N_SFT(H*)) and (ICL, N_ICL(H*)) exists, and every equilibrium has this R* and these probabilities; N_a(H), Φ_a and the fixed points are the argmin, infimum and fixed-point predicates of the Homog definitions; reason: the theorem both exhibits the equilibrium and characterizes it; the minimizers are unique (Proposition D.3)
--   - reading: user type t = (d, r, σ̄, σ̃, m, π, τ) in 'any compact, feasible subset of these parameters' (p. 15); 'feasible' is not defined → t ∈ ℝ⁷ with 0 < d, 0 ≤ r ≤ d, σ̄ ≥ 0, σ̃ > 0 and m, π, τ > 0 (IsFeasibleType); d and r are real parameters; reason: m, π, τ > 0 is Assumption 3.5 (p. 13); σ̃ > 0 is the noise level of (2.3) (at σ̃ = 0 the ICL error drops discontinuously and no best response exists); Section 4 lets r range over the interval [0, d] (pp. 19–20); every type space with integer d, r is a special case
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Theorem 4.3, p. 18

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **Theorem 4.3** (arXiv:2607.14371v1, p. 18), with parts 3–4 under `r < d`. The homogeneous game
(errors (4.2), `α = 1`, `h(x) = x²`, `R_SFT > R_ICL`, one feasible type) satisfies:
1. `R_SFT N_SFT(H) > R_ICL N_ICL(H)` for every `H > 0` (any minimizers);
2. the fixed points `H*_SFT` and `H*_ICL` exist and are unique, and `H*_SFT > H*_ICL ≥ p`;
3. `ψ` is strictly increasing in `H > 0`; if `r < d` it has a unique root `H*_sep > 0`;
4. if `r < d`, with `H* = max{H*_ICL, min{H*_sep, H*_SFT}}`, the game has an equilibrium with
   `R* = √(H* − p)` that plays `(SFT, N_SFT(H*))` with probability
   `λ = (√(H* − p) − R_ICL N_ICL(H*))/(R_SFT N_SFT(H*) − R_ICL N_ICL(H*))` and
   `(ICL, N_ICL(H*))` with probability `1 − λ`, and every equilibrium has this `R*` and these
   probabilities. -/
theorem theorem_4_3 (t : UserType) (ht : IsFeasibleType t) (RI RS p : ℝ) (hRI : 0 < RI)
    (hRS : RI < RS) (hp : 0 < p) :
    (∀ H : ℝ, 0 < H → ∀ NS NI : ℝ≥0, IsOptN t RI RS .SFT H NS → IsOptN t RI RS .ICL H NI →
        RI * (NI : ℝ) < RS * (NS : ℝ)) ∧
    (∃! H : ℝ, IsWithinFixedPt t RI RS p .SFT H) ∧ (∃! H : ℝ, IsWithinFixedPt t RI RS p .ICL H) ∧
    (∀ HS HI : ℝ, IsWithinFixedPt t RI RS p .SFT HS → IsWithinFixedPt t RI RS p .ICL HI →
        p ≤ HI ∧ HI < HS) ∧
    StrictMonoOn (psi t RI RS) (Ioi 0) ∧
    (t.r < t.d → ∃! H : ℝ, IsSepRoot t RI RS H) ∧
    (t.r < t.d → ∀ HS HI Hsep : ℝ, IsWithinFixedPt t RI RS p .SFT HS →
      IsWithinFixedPt t RI RS p .ICL HI → IsSepRoot t RI RS Hsep →
      ∃ NS NI : ℝ≥0, IsOptN t RI RS .SFT (max HI (min Hsep HS)) NS ∧
        IsOptN t RI RS .ICL (max HI (min Hsep HS)) NI ∧
        (∃ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R ∧
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI))) ∧
        ∀ (π : Kernel Unit Action) (R : ℝ≥0), (homGame t RI RS p).IsEquilibrium π R →
          (R : ℝ) = Real.sqrt (max HI (min Hsep HS) - p) ∧
          π () {(Alg.SFT, NS)} = ENNReal.ofReal
            ((Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI)) ∧
          π () {(Alg.ICL, NI)} = ENNReal.ofReal (1 -
            (Real.sqrt (max HI (min Hsep HS) - p) - RI * NI) / (RS * NS - RI * NI))) := by sorry

end SFTvsICL
