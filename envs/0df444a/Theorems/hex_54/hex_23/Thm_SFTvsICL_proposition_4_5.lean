-- Prove2me | Theorems.hex_54.hex_23.Thm_SFTvsICL_proposition_4_5
-- name    : SFTvsICL.proposition_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:05.594005+00:00
-- url     : https://prove2.me/theorems/54236070-70a4-55ca-ab9d-8664cff85e64
-- title:
--   Proposition 4.5 — R* first increases and eventually decreases in the task noise σ̃
-- statement:
--   Consider the homogeneous game with errors (4.2), $\alpha=1$, $h(R)=R^2$, $0<R_{\rm ICL}<R_{\rm SFT}$, $p>0$, and type parameters $d>0$, $0\le r\le d$, $\bar\sigma\ge0$, $m,\pi,\tau>0$. There exist $0<\tilde\sigma_1\le\tilde\sigma_2$, depending on all the other parameters, such that the equilibrium congestion level $R^*$ is increasing in $\tilde\sigma$ on $[0,\tilde\sigma_1]$ and decreasing in $\tilde\sigma$ on $[\tilde\sigma_2,\infty)$ (weak monotonicity).
--
--   Differences from the source:
--   - reading: σ̃ ∈ [0, ∞) for the game (4.2) → σ̃ ranges over [0, ∞) (setSigt); the other type parameters are feasible; reason: as printed; at σ̃ = 0 the convention E_SFT(0) = 0 (σ̃²d = 0) gives the limit equilibrium R* = 0
--   - reading: 'there exist two numbers σ̃₁ ≤ σ̃₂ … when σ̃ ∈ [0, σ̃₁], R* is increasing in σ̃' → 0 < σ̃₁ ≤ σ̃₂; reason: with σ̃₁ = 0 part 1 is about the single point σ̃ = 0 and says nothing; the proposition's 'first increases' (p. 20) and its proof (σ̃₁ is the intersection of H*_SFT and H*_sep, p. 63) give σ̃₁ > 0
--   - reading: 'the equilibrium congestion level R*' as a function of a parameter, 'increasing' in the weak sense of p. 19 → IsEqCong: R is the congestion level of some equilibrium; EqIncreasingOn/EqDecreasingOn compare every pair of equilibrium levels (weakly); reason: R* is unique (Theorem 4.1's uniqueness argument), so this is the paper's function R*; no existence or closed form is assumed
--   - reading: R_a units of resource per sample with R_SFT > R_ICL (p. 9) → 0 < R_ICL < R_SFT; reason: a per-sample resource amount is positive; with R_ICL = 0 ICL samples are free and the ICL best response does not exist
--   - encoding: (4.2) with α = 1: E_SFT(N) = 2σ̃²d/N, lim_{N↓0} E_SFT(N) = +∞ (p. 17); Φ_a(H) = min_{N ≥ 0}, N_a(H) = argmin → err42 with E_SFT(0) = ⊤ if σ̃²d > 0 and 0 otherwise; Φ_a(H) is the EReal infimum over N ≥ 0; N_a(H) is the predicate IsOptN (N is a minimizer); reason: the limit value at N = 0; identical for N > 0; the infimum is the minimum where it is attained
--   - encoding: policy profile: a measurable π : T → Δ(A × [0, ∞)); optimality π*_t(BR(t, R*)) = 1 for T-a.e. t; consistency R* = R(π*), R* ∈ ℝ (Definition 2.1, p. 9) → π a Markov kernel; for T-a.e. t, π_t-almost every action is a best response; the congestion (2.7) is a lower integral in ℝ≥0∞ equal to R* : ℝ≥0; reason: a Markov kernel is a measurable map into probability measures; R(π) ≥ 0, so a real R* = R(π*) is nonnegative; the lower integral has no junk value
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition 4.5, p. 20

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

namespace SFTvsICL

open Set
open scoped NNReal

/-- **Proposition 4.5** (arXiv:2607.14371v1, p. 20). Homogeneous game (errors (4.2), `α = 1`,
`h(R) = R²`, `R_SFT > R_ICL`). There exist `0 < σ̃₁ ≤ σ̃₂`, depending on all the other parameters, such
that the equilibrium congestion `R*` is increasing in `σ̃` on `[0, σ̃₁]` and decreasing in `σ̃` on
`[σ̃₂, ∞)` (weak monotonicity, p. 19). -/
theorem proposition_4_5 (t : UserType) (hd : 0 < t.d) (hr : 0 ≤ t.r) (hrd : t.r ≤ t.d)
    (hsb : 0 ≤ t.sigbar) (hm : 0 < t.m) (hpi : 0 < t.piv) (htau : 0 < t.tau) (RI RS p : ℝ)
    (hRI : 0 < RI) (hRS : RI < RS) (hp : 0 < p) :
    ∃ s1 s2 : ℝ, 0 < s1 ∧ s1 ≤ s2 ∧
      EqIncreasingOn (fun x R => IsEqCong (t.setSigt x) RI RS p R) (Icc 0 s1) ∧
      EqDecreasingOn (fun x R => IsEqCong (t.setSigt x) RI RS p R) (Ici s2) := by sorry

end SFTvsICL
