-- Prove2me | Theorems.hex_51.hex_3f.Thm_QNonlinSingle_lemma_S1
-- name    : QNonlinSingle.lemma_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:05.754761+00:00
-- url     : https://prove2.me/theorems/513f9426-1dc0-5077-825c-dc658b893c59
-- title:
--   Lemma S1 — the collision estimator M̂^U_k is unbiased for ζ_k under a unitary k-design
-- statement:
--   Let $d=2^n$, $\rho$ a state, $1\le k\le N_M$ and $\mathcal E_k$ a unitary $k$-design. Then $\mathbb E[\hat M^U_k]=\zeta_k=\frac1{k!}\sum_{\pi\in S_k}\operatorname{tr}(\rho^{\otimes k}R_\pi)$, the expectation being over $U\sim\mathcal E_k$ and the $N_M$ Born-rule outcomes.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ℰ forms a unitary k-design: Φ_ℰ = Φ_H for the k-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (k) (published: equal moment operators E[U^{⊗k} ⊗ Ū^{⊗k}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - encoding: Lemma stated for the order k of the estimator (Algorithm 1 uses k = 1, …, t) → 1 ≤ k; reason: k = 0 has no collision estimator
--   - encoding: the estimator sums over i₁ < ⋯ < i_k ≤ N_M (implicitly N_M ≥ k) → hypothesis k ≤ N_M; reason: for N_M < k the normalization binom(N_M,k) vanishes and the estimator is undefined; Lean's x/0 = 0 would make the identity false
-- source:
--   arXiv:2605.09958v2, Lemma S1, SM p. 4 (PDF 14)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S1, SM p. 4 (PDF 14): under a unitary `k`-design the collision
estimator is unbiased, `E[M̂^U_k] = ζ_k`, the expectation being over `U ∼ ℰ_k` and the `N_M`
Born-rule outcomes. -/
theorem lemma_S1 (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (μH ν : Measure (U (2 ^ n))) (hH : IsHaarProb μH)
    (hν : IsExactDesign μH ν k) :
    expect (cbneSetting ν ρ NM) (fun x => Mhat k x.2) = zeta ρ k := by sorry

end QNonlinSingle
