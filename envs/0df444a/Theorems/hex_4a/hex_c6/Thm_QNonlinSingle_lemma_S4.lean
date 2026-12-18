-- Prove2me | Theorems.hex_4a.hex_c6.Thm_QNonlinSingle_lemma_S4
-- name    : QNonlinSingle.lemma_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:40.893214+00:00
-- url     : https://prove2.me/theorems/4ac62924-d043-51c6-aff8-6efca36e4a11
-- title:
--   Lemma S4 — bias of M̂^U_k under a µ-approximate k-design is at most µζ_k
-- statement:
--   Let $d=2^n$, $\rho$ a state, $1\le k\le N_M$ and $\mathcal E^\mu_k$ a $\mu$-approximate unitary $k$-design (S8). Then $|\mathbb E_{U\sim\mathcal E^\mu_k,b_U}[\hat M^U_k]-\zeta_k|\le\mu\,\zeta_k$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: µ-approximate k-design (1−µ)Φ_H ≼ Φ_ℰ ≼ (1+µ)Φ_H in the CP order (S8) → IsHaarProb μH ∧ IsApproxDesign μH ν k µ (Choi matrices of the differences positive semidefinite); reason: Choi's theorem: a map is CP iff its Choi matrix is PSD
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - encoding: Lemma stated for the order k of the estimator (Algorithm 1 uses k = 1, …, t) → 1 ≤ k; reason: k = 0 has no collision estimator
--   - encoding: the estimator sums over i₁ < ⋯ < i_k ≤ N_M (implicitly N_M ≥ k) → hypothesis k ≤ N_M; reason: for N_M < k the normalization binom(N_M,k) vanishes and the estimator is undefined; Lean's x/0 = 0 would make the identity false
-- source:
--   arXiv:2605.09958v2, Lemma S4, SM p. 7 (PDF 17)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S4, SM p. 7 (PDF 17): under a `μ`-approximate unitary `k`-design,
`|E[M̂^U_k] − ζ_k| ≤ μ ζ_k`. -/
theorem lemma_S4 (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ)
    (μH ν : Measure (U (2 ^ n))) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν k mu) :
    |expect (cbneSetting ν ρ NM) (fun x => Mhat k x.2) - zeta ρ k| ≤ mu * zeta ρ k := by sorry

end QNonlinSingle
