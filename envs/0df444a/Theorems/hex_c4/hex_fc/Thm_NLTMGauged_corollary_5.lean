-- Prove2me | Theorems.hex_c4.hex_fc.Thm_NLTMGauged_corollary_5
-- name    : NLTMGauged.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:17.207283+00:00
-- url     : https://prove2.me/theorems/c4fc980e-0516-5d1f-897d-7a32f9bc7550
-- title:
--   Corollary 5 — intrinsic NLTM: a frustration-free qubit local Hamiltonian family with C^(dmax)_magic > κ log N − (1/5) log log dmax − c below energy density ε
-- statement:
--   There is a family of frustration-free qubit local Hamiltonians $H_N$, with $m_N=\Theta(N)$ local terms (each $0\le h\le I$, supported on at most $\ell$ qubits), and constants $\varepsilon,\kappa,c>0$, independent of $N$, such that for every given $d_{\max}\ge2$ and all sufficiently large $N$, every $N$-qubit state $\rho$ with low energy density $\mathrm{Tr}(H_N\rho)/N\le\varepsilon$ obeys
--   $$\mathscr C^{(d_{\max})}_{\rm magic}(\rho)>\kappa\log N-\tfrac15\log\log d_{\max}-c.$$
--
--   Differences from the source:
--   - encoding: C^(dmax)_magic(ρ) > b, a minimum over preparations of the maximal branch depth → MagicDepthGT dmax ρ b: every preparation of ρ at bound dmax has maximal branch depth > b; reason: min over preparations of max_j depth > b iff every preparation has max_j depth > b; no infimum over a possibly empty set
--   - encoding: a family of Hamiltonians H_N; 'for all sufficiently large N' → an infinite set S of sizes; ∃ N₀ (depending on dmax), ∀ N ∈ S, N ≥ N₀; reason: the family is defined on its sizes; N₀ follows ∀ dmax as in the printed order
--   - encoding: m = Θ(N); bounded locality (and degree) → ∃ 0 < c₁ ≤ c₂ with c₁N ≤ m_N ≤ c₂N; ∃ ℓ (g) with every term supported on ≤ ℓ qubits (every qubit in ≤ g term supports); reason: the standard meaning of the asymptotic notation, uniform over the family
--   - encoding: frustration-free / zero ground energy → ker H ≠ 0; reason: the terms are positive semidefinite, so the ground energy is 0 iff some nonzero vector is annihilated by H
--   - reading: local Hamiltonian terms → terms with 0 ≤ h ≤ I supported on at most ℓ qubits (the standing convention of Section 2.2); reason: the terms of the paper's family (Theorems 3-4) satisfy 0 ≤ h ≤ I
--   - reading: log (base not printed) → Real.logb 2 (log₂); reason: the thresholds are derived from 2^{5D/2} and 2^D ≤ c n^{1/5} (Eqs. (21)-(22), (188)-(189)), so log is log₂
--   - encoding: n-qubit state ρ and Tr(Hρ) → density matrix on (Fin n → Fin 2) and Re Tr(Hρ); reason: Tr(Hρ) is real for Hermitian H and a state ρ
--   - encoding: '= Ω(log N)' at the end of (9) → not stated separately; reason: a consequence of the displayed bound
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Corollary 5, p. 5

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
import Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness

open Matrix

namespace NLTMGauged

/-- **Corollary 5** (intrinsic NLTM, arXiv:2609.40220v1, p. 5). There is a family of
frustration-free qubit local Hamiltonians `H_N = Σ_{i<m_N} h_{N,i}` (an infinite set `S` of sizes
`N`; terms `0 ≤ h ≤ I` on at most `ℓ` qubits; `ker H_N ≠ 0`), with `m_N = Θ(N)` local terms, and
constants `ε, κ, c > 0`, independent of `N`, such that for every given `dmax ≥ 2` and all
sufficiently large `N ∈ S`, every `N`-qubit state `ρ` with `Tr(H_N ρ)/N ≤ ε` obeys
`C^{(dmax)}_magic(ρ) > κ log N − (1/5) log log dmax − c` (`log = log₂`). -/
theorem corollary_5 :
    ∃ (S : Set ℕ) (m : ℕ → ℕ) (h : (N : ℕ) → Fin (m N) → QOp (Fin N)),
      S.Infinite ∧ (∀ N ∈ S, ∀ i, IsLocalTerm (h N i)) ∧
      (∃ ℓ : ℕ, ∀ N ∈ S, TermsLocal (h N) ℓ) ∧
      (∀ N ∈ S, matKer (hamOf (h N)) ≠ ⊥) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ N ∈ S, c₁ * N ≤ m N ∧ (m N : ℝ) ≤ c₂ * N) ∧
      ∃ ε κ c : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < c ∧
        ∀ dmax : ℕ, 2 ≤ dmax → ∃ N₀ : ℕ, ∀ N ∈ S, N₀ ≤ N →
          ∀ ρ : QOp (Fin N), IsDensity ρ → (hamOf (h N) * ρ).trace.re / N ≤ ε →
            MagicDepthGT dmax ρ
              (κ * Real.logb 2 N - 1 / 5 * Real.logb 2 (Real.logb 2 dmax) - c) := by sorry

end NLTMGauged
