-- Prove2me | Theorems.hex_7b.hex_87.Thm_FaginSpectra_theorem_33
-- name    : FaginSpectra.theorem_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:56.353001+00:00
-- url     : https://prove2.me/theorems/7b87100b-50c4-5e66-a7ec-09b8fe215b3b
-- title:
--   Theorem 33 (corrected: NP with time $(l+1)^k$): $B\in\mathrm{NP}_1$ iff $B=\{n:2^n\in A\}$ for some $A\in\mathrm{NP}$
-- statement:
--   For $B\subseteq\mathbb Z^+$: $B\in\mathrm{NP}_1$ iff there is a set $A$ of positive integers in $\mathrm{NP}$ with $B=\{n:2^n\in A\}$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 33, p. 70 (PDF 29)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 33 (p. 70, PDF 29). For `B ⊆ ℤ⁺`: `B ∈ NP₁` iff `B = {n : 2ⁿ ∈ A}` for some `A ∈ NP`. -/
theorem theorem_33 (B : Set ℕ+) :
    NP1 (numLang B) ↔ ∃ A : Set ℕ+, NP (numLang A) ∧ B = {n : ℕ+ | (2 : ℕ+) ^ (n : ℕ) ∈ A} := by sorry

end FaginSpectra
