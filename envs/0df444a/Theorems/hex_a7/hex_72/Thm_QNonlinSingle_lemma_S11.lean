-- Prove2me | Theorems.hex_a7.hex_72.Thm_QNonlinSingle_lemma_S11
-- name    : QNonlinSingle.lemma_S11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:55.077902+00:00
-- url     : https://prove2.me/theorems/a7722d9d-4354-54ef-b96a-00a0adf21646
-- title:
--   Lemma S11 — bias of Γ̂^U_k(O) under a µ-approximate (k+1)-design is at most µξ^O_k
-- statement:
--   Let $d=2^n$, $\rho$ a state, $O\succeq0$, $1\le k\le N_M$ and $\mathcal E^\mu_{k+1}$ a $\mu$-approximate unitary $(k+1)$-design. Then $|\mathbb E[\hat\Gamma^U_k(O)]-\xi^O_k|\le\mu\,\xi^O_k$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: µ-approximate (k+1)-design (S8) → IsHaarProb μH ∧ IsApproxDesign μH ν (k+1) µ; reason: Choi's theorem
--   - encoding: E and Var over U ∼ ℰ and the N_M Born-rule outcomes b_U → expect / var (Bochner integral of the bounded estimator) under cbneSetting ν ρ N_M, the joint law of (U, b_U); reason: the paper's E_U E_{b_U} is this joint expectation (Lemma S1 proof)
--   - encoding: Lemma stated for the order k of the estimator (Algorithm 1 uses k = 1, …, t) → 1 ≤ k; reason: k = 0 has no collision estimator
--   - encoding: the estimator sums over i₁ < ⋯ < i_k ≤ N_M (implicitly N_M ≥ k) → hypothesis k ≤ N_M; reason: for N_M < k the normalization binom(N_M,k) vanishes and the estimator is undefined; Lean's x/0 = 0 would make the identity false
-- source:
--   arXiv:2605.09958v2, Lemma S11, SM p. 16 (PDF 26)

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

/-- arXiv:2605.09958v2, Lemma S11, SM p. 16 (PDF 26): under a `μ`-approximate unitary
`(k+1)`-design, `|E[Γ̂^U_k(O)] − ξ^O_k| ≤ μ ξ^O_k` for every observable `O ≥ 0`. -/
theorem lemma_S11 (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (hO : O.PosSemidef) (μH ν : Measure (U (2 ^ n))) (mu : ℝ)
    (hH : IsHaarProb μH) (hν : IsApproxDesign μH ν (k + 1) mu) :
    |expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) - xi ρ O k| ≤
      mu * xi ρ O k := by sorry

end QNonlinSingle
