-- Prove2me | Theorems.hex_b0.hex_84.Thm_FaginSpectra_theorem_14
-- name    : FaginSpectra.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:11.671753+00:00
-- url     : https://prove2.me/theorems/b0840132-496c-594c-9f04-5b74b2f2c2d4
-- title:
--   Theorem 14 (corrected: P, NP with time $(l+1)^k$): $\mathrm{NP}_1=\mathrm P_1$ iff $S'\in\mathrm P_1$ for all $S\in\mathrm P$ iff for all $S\in\mathrm{NP}$
-- statement:
--   The following three statements are equivalent: (1) $\mathrm{NP}_1=\mathrm P_1$; (2) for every set $S$ of positive integers in $\mathrm P$, $S'=\{\mathrm{len}(n):n\in S\}$ is in $\mathrm P_1$; (3) for every set $S$ of positive integers in $\mathrm{NP}$, $S'\in\mathrm P_1$.
--
--   Differences from the source:
--   - correction: P, NP: recognizable (non)deterministically in time l ↦ l^k (p. 51) → time l ↦ (l + 1)^k; reason: boundary convention: l^k allows 0 steps on the empty word and 1 step on words of length 1, and a machine that accepts a one-letter word w within one step accepts every word beginning with w; so literally {0} ∉ NP and {Λ} ∉ NP while their complements are in P, contradicting the paper's Theorem 4 (P closed under complement); (l + 1)^k ≤ l^{2k} for l ≥ 2, so the repaired classes agree with the printed ones on all words of length ≥ 2 up to the choice of k (see DISPROOF.md)
--   - reading: 'If S ∈ P (NP), then S′ ∈ P₁' with S′ = {len(n) : n ∈ S} 'for each set S of words' → S ranges over sets of positive integers (Set ℕ+, as binary numerals), S′ = lenSet S; reason: S′ ∈ P₁ treats S′ as a set of positive integers, and the proof guesses 'a number n of length m'; for a set of words containing the empty word len would take the value 0, which is not a positive integer
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 14, p. 61 (PDF 20)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 14 (p. 61, PDF 20). The following are equivalent: (1) `NP₁ = P₁`; (2) if `S ∈ P`, then
`S′ ∈ P₁`; (3) if `S ∈ NP`, then `S′ ∈ P₁` (`S` a set of positive integers,
`S′ = {len(n) : n ∈ S}`). -/
theorem theorem_14 :
    (NP1eqP1 ↔ ∀ S : Set ℕ+, P (numLang S) → P1 (numLang (lenSet S))) ∧
    (NP1eqP1 ↔ ∀ S : Set ℕ+, NP (numLang S) → P1 (numLang (lenSet S))) := by sorry

end FaginSpectra
