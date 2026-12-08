-- Prove2me | Theorems.hex_97.hex_8f.Thm_FaginSpectra_theorem_34
-- name    : FaginSpectra.theorem_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:07.208695+00:00
-- url     : https://prove2.me/theorems/978fd875-c881-5b84-ac8f-8eaad6d7c759
-- title:
--   Theorem 34 (corrected: NP with time $(l+1)^k$): an NP set $A$ with $\{n:2^n\in A\}\notin\mathrm{NP}$
-- statement:
--   There is a set $A$ of positive integers in $\mathrm{NP}$ such that $\{n:2^n\in A\}$ is not in $\mathrm{NP}$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 34, p. 71 (PDF 30)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 34 (p. 71, PDF 30). There is a set `A` of positive integers in `NP` such that
`{n : 2ⁿ ∈ A}` is not in `NP`. -/
theorem theorem_34 :
    ∃ A : Set ℕ+, NP (numLang A) ∧ ¬ NP (numLang {n : ℕ+ | (2 : ℕ+) ^ (n : ℕ) ∈ A}) := by sorry

end FaginSpectra
