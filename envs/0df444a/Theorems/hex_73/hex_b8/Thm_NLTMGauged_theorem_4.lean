-- Prove2me | Theorems.hex_73.hex_b8.Thm_NLTMGauged_theorem_4
-- name    : NLTMGauged.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:13.575232+00:00
-- url     : https://prove2.me/theorems/73b8508c-27ee-510d-9b14-c2f7323103c4
-- title:
--   Theorem 4 — a frustration-free qubit Hamiltonian family with m = Θ(N), bounded locality and degree, satisfying the hypotheses of Theorem 3 and with positive rate
-- statement:
--   There is a family of frustration-free qubit Hamiltonians $H_\nu$ on $N_\nu\to\infty$ qubits, with $m_\nu=\Theta(N_\nu)$ terms and bounded locality and degree, satisfying the hypotheses of Theorem 3, including (i)–(iii): $0\le h\le I$, uniformly bounded supports, nonzero ground spaces $\mathcal C_N=\ker H_N$, constants $\Delta_*,\sigma_*>0$ with $d(\mathcal C_N)\ge\Delta_*N$ and $H_N/m_N\ge\sigma_*\Delta_{\mathcal C_N}/N$, and primes $p_N\mid\dim\mathcal C_N$ with $p_N\to\infty$. Their ground spaces also have positive constant coding rate: $\log_2\dim\mathcal C_N\ge rN$ for a constant $r>0$.
--
--   Differences from the source:
--   - encoding: family H_ν on N_ν → ∞ qubits → an infinite set S of sizes N, the member of size N acting on N qubits; reason: same families (the sizes N_ν are distinct and unbounded)
--   - encoding: satisfying the hypotheses of Theorem 3, including (i)-(iii) → IntrinsicCriterionHyp, the same predicate that is Theorem 3's hypothesis; reason: Corollary 5 is visibly the combination
--   - encoding: (ii) H_n/m_n ≥ σ* Δ_{C_n}/n → H_n − (σ* m_n/n) Δ_{C_n} ⪰ 0; reason: multiplied out by m_n, the form the proof uses (Eq. (18)); avoids dividing by m_n
--   - encoding: d(C) ∈ ℕ (smallest support of a detected operator) → codeDistance C ∈ ℕ∞, ⊤ when no operator is detected; comparisons with reals via ENNReal.ofReal; reason: no instance changes; for dim C = 1 the paper's minimum is over an empty set
--   - encoding: m = Θ(N); bounded locality (and degree) → ∃ 0 < c₁ ≤ c₂ with c₁N ≤ m_N ≤ c₂N; ∃ ℓ (g) with every term supported on ≤ ℓ qubits (every qubit in ≤ g term supports); reason: the standard meaning of the asymptotic notation, uniform over the family
--   - encoding: frustration-free / zero ground energy → ker H ≠ 0; reason: the terms are positive semidefinite, so the ground energy is 0 iff some nonzero vector is annihilated by H
--   - encoding: positive constant coding rate → ∃ r > 0, ∀ N ∈ S, r N ≤ log₂ dim ker H_N; reason: rate of a nonadditive qubit code = log₂ dim / number of qubits
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Theorem 4, p. 5

import Mathlib
import Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness

open Matrix

namespace NLTMGauged

/-- **Theorem 4** (locally testable codes for intrinsic NLTM, arXiv:2609.40220v1, p. 5). There is a
family of frustration-free qubit Hamiltonians `H_N = Σ_{i<m_N} h_{N,i}` on `N → ∞` qubits (an
infinite set `S` of sizes), with `m_N = Θ(N)` terms and bounded locality and degree, satisfying
the hypotheses of Theorem 3, including (i)-(iii) (`IntrinsicCriterionHyp`, which contains
`0 ≤ h ≤ I`, bounded supports, `ker H_N ≠ 0`, linear distance, operator soundness and a growing
prime divisor of `dim ker H_N`). Their ground spaces also have positive constant coding rate:
`log₂ dim ker H_N ≥ r N` for a constant `r > 0`. -/
theorem theorem_4 :
    ∃ (S : Set ℕ) (m : ℕ → ℕ) (h : (N : ℕ) → Fin (m N) → QOp (Fin N)) (Δs σs : ℝ)
      (p : ℕ → ℕ),
      IntrinsicCriterionHyp S m h Δs σs p ∧
      (∃ ℓ g : ℕ, ∀ N ∈ S, TermsLocal (h N) ℓ ∧ TermsDegree (h N) g) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ N ∈ S, c₁ * N ≤ m N ∧ (m N : ℝ) ≤ c₂ * N) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ N ∈ S,
        r * N ≤ Real.logb 2 (Module.finrank ℂ (matKer (hamOf (h N))))) := by sorry

end NLTMGauged
