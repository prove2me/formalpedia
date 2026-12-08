-- Prove2me | Theorems.hex_86.hex_0d.Thm_FaginSpectra_theorem_13
-- name    : FaginSpectra.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:56.087422+00:00
-- url     : https://prove2.me/theorems/860d8f63-c1f6-5570-a8c6-3a3d2d688015
-- title:
--   Theorem 13 (corrected: NP with time $(l+1)^k$): $A\in\mathrm{NP}$ implies $\{n:2^n+1\in A\}\in\mathrm{NP}_1$
-- statement:
--   If $A\subseteq\mathbb Z^+$ is in $\mathrm{NP}$, then $\{n:2^n+1\in A\}$ is in $\mathrm{NP}_1$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 13, p. 61 (PDF 20)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 13 (p. 61, PDF 20). If `A ⊆ ℤ⁺` is in `NP`, then `{n : 2ⁿ + 1 ∈ A}` is in `NP₁`. -/
theorem theorem_13 (A : Set ℕ+) (hA : NP (numLang A)) :
    NP1 (numLang {n : ℕ+ | (2 : ℕ+) ^ (n : ℕ) + 1 ∈ A}) := by sorry

end FaginSpectra
