-- Prove2me | Theorems.hex_4b.hex_aa.Thm_AsymTradingProphets_lemma_D_1
-- name    : AsymTradingProphets.lemma_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:25.487081+00:00
-- url     : https://prove2.me/theorems/4baa1cea-ed33-5d92-b3d0-858271a498af
-- title:
--   Lemma D.1 — Algorithm 3 earns ≥ (1 − E[X_T]/B0 − (T−τ)/T − E[M⁺_τ]/Γ)·LP(y*, z*) (corrected: needs average buy price b̄ ≥ 0; ξ_t indicator 1[t ≤ τ])
-- statement:
--   Lemma D.1 (arXiv:2607.01516v1, p. 29). For Algorithm 3 run on an optimal solution $(y^*,z^*)$ of LPIID satisfying (8), with $B_0\ge1$ (and Appendix D's standing reductions), if the average buying price $\bar b=\sum_k b(k)z^*_k/\alpha_B$ is nonnegative, then its expected profit is at least $\left(1-\frac{\mathbb E[X_T]}{B_0}-\frac{T-\tau}{T}-\frac{\mathbb E[M^+_\tau]}{\Gamma}\right)\mathrm{LP}(y^*,z^*)$.
--
--   Differences from the source:
--   - correction: 'The competitive ratio of Algorithm 3 is lower-bounded by 1 - E[X_T]/B0 - (T-τ)/T - E[M^+_τ]/Γ' for every instance (p. 29) → added hypothesis hbbar : 0 ≤ Σ_k b(k) z*_k (i.e. b̄ ≥ 0); reason: the last inequality of the proof (p. 31) bounds E[M^+_τ](s̄-b̄) by LP(y*,z*)·E[M^+_τ]/Γ, which needs Γ(s̄-b̄) ≤ B0 s̄ + Tα_B(s̄-b̄), i.e. b̄ ≥ 0. Counterexample without it (DISPROOF.md): types (b,s) = (-1, 0) w.p. 1/4 and (+∞, 0) w.p. 3/4, T = 400, B = 2, B0 = 1, y* = (0, 1/4 + 1/400), z* = (1/4, 0) (optimal, (8), Γ = 101 ≥ 196 log² 2, B ≤ 2Γ, τ = 41): exact computation gives E[ALG] ≈ 6.9751 < 7.0075 ≈ bound. Excluded cases: instances whose optimal rounding buys at a negative average price
--   - correction: ξ_t = -1[1 - y*_{k_t}/p(k_t) ≤ ρ_t ≤ 1] + 1[0 ≤ ρ_t ≤ z*_{k_t}/p(k_t)] · 1[t ≥ τ + 1] (p. 28) → alg3Xi uses 1[t ≤ τ] in place of 1[t ≥ τ + 1]; reason: typo: Algorithm 3 line 7 (p. 16) buys only when t ≤ τ, p. 29 states Pr[ξ_t = 1] = α_B for t ≤ τ, and the proof of Lemma D.1 uses N^+_T = N^+_τ
--   - reading: Appendix D's reductions 'B ≤ 2Γ' and 'Γ ≥ 196 log² B', assumed without loss of generality for Algorithm 3 (p. 30) → hypotheses hBΓ : B ≤ 2Γ and hΓ : 196 (log B)² ≤ Γ, with B0 ≥ 1, B0 ≤ B, (y*, z*) optimal for LPIID and (8); reason: these are the standing assumptions of Appendix D (they make τ ≥ 0); log is the natural logarithm (p. 33 uses exp(-3 log B) = B^{-3})
--   - encoding: the run of Algorithm 3 on T i.i.d. requests (pp. 16, 28-29) → the probability space Alg3Space of the types k_t (i.i.d. with law p) and the draws ρ_t (i.i.d. uniform on [0,1]); X_t, M^+_t and the profit are functions on it; reason: the type of a tuple is a bijective relabelling of the tuple, so this is the law of Algorithm 3's run; the boundary event in which ρ_t lies in both intervals has probability 0
--   - encoding: competitive ratio against LP(y*, z*) → E[ALG] ≥ (ratio) · LP(y*, z*), nothing divided by LP(y*, z*); reason: LP(y*, z*) may be 0; multiplying out is the meaning of the ratio bound
--   - generalization: standing convention B ≤ B0 + T (p. 3) → not assumed (B0 ≤ T follows from (8), since α_S ≤ 1); reason: the convention is 'only for simplicity' (p. 3) and Appendix D's proofs do not use it; the source's instances are a special case
--   - encoding: expectations E[·] of the random quantities of the statement → the conclusion also asserts that these quantities are integrable; reason: guards against the Bochner junk value 0; they are bounded functions of finitely many coordinates, so the conclusion only gets stronger
-- source:
--   arXiv:2607.01516v1, Lemma D.1, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma D.1 (reformulation lemma; arXiv:2607.01516v1, p. 29), corrected: the expected profit of
Algorithm 3 run on an optimal solution `(y*, z*)` of `LPIID` satisfying (8), with `B0 ≥ 1`, is at
least `(1 - E[X_T]/B0 - (T - τ)/T - E[M^+_τ]/Γ) · LP(y*, z*)`, provided the average buying price
`b̄ = Σ_k b(k) z*_k / α_B` of the rounding is nonnegative (`Σ_k b(k) z*_k ≥ 0`; the proof's last
step uses it, and the lemma fails without it). -/
theorem lemma_D_1 {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (hB : 1 ≤ B) (hB0 : 1 ≤ B0) (hB0B : B0 ≤ B)
    (y z : Fin K → ℝ) (hopt : d.IIDOptimal T B B0 y z) (h8 : Cond8 T B0 y z)
    (hBΓ : (B : ℝ) ≤ 2 * Gamma T y) (hΓ : 196 * Real.log B ^ 2 ≤ Gamma T y)
    (hbbar : 0 ≤ ∑ k, (d.b k).untopD 0 * z k) :
    Integrable (alg3Profit d T B B0 y z) (alg3Law d T) ∧
    Integrable (fun ω => (alg3X d T B B0 y z T ω : ℝ)) (alg3Law d T) ∧
    Integrable (fun ω => (alg3Mplus d T B B0 y z (alg3Tau T B y).toNat ω : ℝ)) (alg3Law d T) ∧
    (1 - (∫ ω, (alg3X d T B B0 y z T ω : ℝ) ∂alg3Law d T) / B0 - ((T : ℝ) - alg3Tau T B y) / T -
        (∫ ω, (alg3Mplus d T B B0 y z (alg3Tau T B y).toNat ω : ℝ) ∂alg3Law d T) / Gamma T y) *
        d.IIDLP T y z ≤
      ∫ ω, alg3Profit d T B B0 y z ω ∂alg3Law d T := by sorry

end AsymTradingProphets
