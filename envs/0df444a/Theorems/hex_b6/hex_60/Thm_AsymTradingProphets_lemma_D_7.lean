-- Prove2me | Theorems.hex_b6.hex_60.Thm_AsymTradingProphets_lemma_D_7
-- name    : AsymTradingProphets.lemma_D_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:47.433853+00:00
-- url     : https://prove2.me/theorems/b660fe33-3f0d-507b-bdcb-948a04dc7096
-- title:
--   Lemma D.7 — E[M⁺_τ] ≤ E[X̃⁻_T] for the lazy walk on [0, B] with step probability ᾱ = (α_B + α_S)/2 (corrected: ξ_t indicator 1[t ≤ τ])
-- statement:
--   Lemma D.7 (arXiv:2607.01516v1, p. 34). Let $\tilde X$ be the $T$-step lazy walk on $[0,B]$ from $0$ whose steps are $+1$ and $-1$ with probability $\bar\alpha=(\alpha_B+\alpha_S)/2$ each and $0$ otherwise, steps leaving $[0,B]$ being blocked, and $\tilde X^-_T$ the number of rounds with $\tilde X_{t-1}=0$ and step $-1$. For Algorithm 3 (on an optimal $(y^*,z^*)$ satisfying (8), $B_0\ge1$, $B\le2\Gamma$, $\Gamma\ge196\log^2B$): $\mathbb E[M^+_\tau]\le\mathbb E[\tilde X^-_T]$.
--
--   Differences from the source:
--   - correction: ξ_t = -1[1 - y*_{k_t}/p(k_t) ≤ ρ_t ≤ 1] + 1[0 ≤ ρ_t ≤ z*_{k_t}/p(k_t)] · 1[t ≥ τ + 1] (p. 28) → alg3Xi uses 1[t ≤ τ] in place of 1[t ≥ τ + 1]; reason: typo: Algorithm 3 line 7 (p. 16) buys only when t ≤ τ, p. 29 states Pr[ξ_t = 1] = α_B for t ≤ τ, and the proof of Lemma D.1 uses N^+_T = N^+_τ
--   - reading: Appendix D's reductions 'B ≤ 2Γ' and 'Γ ≥ 196 log² B', assumed without loss of generality for Algorithm 3 (p. 30) → hypotheses hBΓ : B ≤ 2Γ and hΓ : 196 (log B)² ≤ Γ, with B0 ≥ 1, B0 ≤ B, (y*, z*) optimal for LPIID and (8); reason: these are the standing assumptions of Appendix D (they make τ ≥ 0); log is the natural logarithm (p. 33 uses exp(-3 log B) = B^{-3})
--   - encoding: the run of Algorithm 3 on T i.i.d. requests (pp. 16, 28-29) → the probability space Alg3Space of the types k_t (i.i.d. with law p) and the draws ρ_t (i.i.d. uniform on [0,1]); X_t, M^+_t and the profit are functions on it; reason: the type of a tuple is a bijective relabelling of the tuple, so this is the law of Algorithm 3's run; the boundary event in which ρ_t lies in both intervals has probability 0
--   - encoding: independent ξ̃_t with Pr[ξ̃_t = 1] = Pr[ξ̃_t = -1] = ᾱ ('ξ_t = 0 otherwise' is a typo for ξ̃_t) → ξ̃_t = 1 if ρ̃_t < ᾱ, -1 if ρ̃_t > 1 - ᾱ, 0 otherwise, for i.i.d. uniform ρ̃_t (lazyStep); reason: the expectation depends only on the law of the steps, which is the stated one (ᾱ ≤ 1/2 since α_B + α_S ≤ Σ_k p(k) = 1)
--   - generalization: standing convention B ≤ B0 + T (p. 3) → not assumed (B0 ≤ T follows from (8), since α_S ≤ 1); reason: the convention is 'only for simplicity' (p. 3) and Appendix D's proofs do not use it; the source's instances are a special case
--   - encoding: expectations E[·] of the random quantities of the statement → the conclusion also asserts that these quantities are integrable; reason: guards against the Bochner junk value 0; they are bounded functions of finitely many coordinates, so the conclusion only gets stronger
-- source:
--   arXiv:2607.01516v1, Lemma D.7, p. 34 (PDF 34)

import Mathlib
import Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma D.7 (arXiv:2607.01516v1, p. 34). Let `X̃` be the `T`-step lazy walk on `[0, B]` from `0`
whose steps are `+1` and `-1` with probability `ᾱ = (α_B + α_S)/2` each (blocked steps stay put),
and `X̃^-_T` the number of rounds blocked by the left boundary. For Algorithm 3 (on an optimal
`(y*, z*)` satisfying (8), `B0 ≥ 1`, `B ≤ 2Γ`, `Γ ≥ 196 log² B`): `E[M^+_τ] ≤ E[X̃^-_T]`. -/
theorem lemma_D_7 {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (hB : 1 ≤ B) (hB0 : 1 ≤ B0) (hB0B : B0 ≤ B)
    (y z : Fin K → ℝ) (hopt : d.IIDOptimal T B B0 y z) (h8 : Cond8 T B0 y z)
    (hBΓ : (B : ℝ) ≤ 2 * Gamma T y) (hΓ : 196 * Real.log B ^ 2 ≤ Gamma T y) :
    Integrable (fun ω => (alg3Mplus d T B B0 y z (alg3Tau T B y).toNat ω : ℝ)) (alg3Law d T) ∧
    Integrable (fun ω => (lazyLeftBlocks ((alphaB z + alphaS y) / 2) T B ω : ℝ)) volume ∧
    ∫ ω, (alg3Mplus d T B B0 y z (alg3Tau T B y).toNat ω : ℝ) ∂alg3Law d T ≤
      ∫ ω, (lazyLeftBlocks ((alphaB z + alphaS y) / 2) T B ω : ℝ) ∂volume := by sorry

end AsymTradingProphets
