-- Prove2me | Theorems.hex_af.hex_f6.Thm_AntiSymCheap_theorem_5
-- name    : AntiSymCheap.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:06.526186+00:00
-- url     : https://prove2.me/theorems/aff63e7f-81b4-5001-a0a0-3238245718f3
-- title:
--   Theorem 5: streaming anti-symmetrization (Algorithm 2) succeeds with probability $\ge1-r(1-\lambda_{\min}/r)^n\ge1-re^{-n\lambda_{\min}/r}$
-- statement:
--   1. **Correctness.** For every $d$, $n$, admissible $W$ and $n$-qudit state $X$, every outcome-$k$ output of Algorithm 2 is anti-symmetric on its $k$ qudits.
--   2. Let $d,n\ge1$, and let $\rho=\sum_{i=1}^r\lambda_i|\varphi_i\rangle\langle\varphi_i|$ be a state on $\mathbb C^d$ of rank $r$ with minimum non-zero eigenvalue $\lambda_{\min}$. On $n$ copies of $\rho$, Algorithm 2 returns $k=r$ qudits in the state proportional to $\Pi^r_{\rm anti}(|\varphi_1\rangle\otimes\cdots\otimes|\varphi_r\rangle)$ with probability $p\ge1-r(1-\lambda_{\min}/r)^n$. Moreover $1-r(1-\lambda_{\min}/r)^n\ge1-r\exp(-n\lambda_{\min}/r)$.
--
--   Differences from the source:
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - encoding: ρ of rank r with minimum non-zero eigenvalue λ_min, ρ = Σ_{i≤r} λ_i|φ_i⟩⟨φ_i| (Eqs. (29), (37)) → hypotheses IsSpectralDecomp ρ λ φ (orthonormal φ_i, λ_i > 0, ρ = Σ λ_i|φ_i⟩⟨φ_i|) and IsMinOf λ λ_min, for every such decomposition; reason: r and λ_min are the rank and least non-zero eigenvalue for every decomposition; quantifying over all decompositions covers degenerate spectra
--   - encoding: "returns the unique anti-symmetric state over the support of ρ with probability at least p₀"; "a state proportional to Π^r_anti(|φ_1⟩⊗⋯⊗|φ_r⟩)" → the outcome-r output equals p·|v⟩⟨v|/⟨v|v⟩ with v = Π^r_anti(φ_1⊗⋯⊗φ_r) and p ≥ p₀; reason: the unnormalized outcome-r output is the probability of that outcome times the returned state
--   - reading: n copies (n ≥ 1 implicit), d → d ≥ 1, n ≥ 1 in the second clause; reason: standing assumption; n counts every copy, including the one first placed in the anti-symmetric register
--   - generalization: "Algorithm 2 is correct, that is, it always returns an anti-symmetric state" on n copies of ρ → anti-symmetry of every output for every n-qudit density input X and every d, n; reason: n copies of ρ are the case X = ρ^{⊗n}
-- source:
--   arXiv:2610.06737v1, Theorem 5, p. 12

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms

/-!
# Theorem 5

arXiv:2610.06737v1, Theorem 5, p. 12 (Algorithm 2, pp. 11-12).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 5 (p. 12): Algorithm 2 is correct — on every input (in particular `n` copies of
`ρ`) every outcome-`k` output is anti-symmetric on its `k` qudits. Furthermore, if
`ρ = Σ_{i=1}^r λ_i|φ_i⟩⟨φ_i|` has rank `r` and minimum non-zero eigenvalue `λ_min`, then on `n`
copies of `ρ` the algorithm returns `k = r` qudits in the state proportional to
`Π^r_anti(|φ_1⟩ ⊗ ⋯ ⊗ |φ_r⟩)` with probability `p ≥ 1 − r(1 − λ_min/r)^n`, and
`1 − r(1 − λ_min/r)^n ≥ 1 − r exp(−nλ_min/r)`. -/
theorem theorem_5 :
    (∀ (d n : ℕ) (W : PrepFamily), IsPrepFamily W → ∀ X : Op d n, IsDensityMatrix X →
      ∀ k : ℕ, antiProjOn d Finset.univ * alg2Out d W X k * antiProjOn d Finset.univ =
        alg2Out d W X k) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ W : PrepFamily, IsPrepFamily W →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ (r : ℕ) (lam : Fin r → ℝ) (φ : Fin r → Fin d → ℂ), IsSpectralDecomp ρ lam φ →
      ∀ lamMin : ℝ, IsMinOf lam lamMin →
        (∃ p : ℝ, 1 - r * (1 - lamMin / r) ^ n ≤ p ∧
          alg2Out d W (tensorPow ρ n) r = (p : ℂ) • rankOneProj (antiTarget φ)) ∧
        1 - r * Real.exp (-(n * lamMin / r)) ≤ 1 - r * (1 - lamMin / r) ^ n) := by sorry

end AntiSymCheap
