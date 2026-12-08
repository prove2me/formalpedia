-- Prove2me | Theorems.hex_79.hex_9b.Thm_FaginSpectra_lemma_28
-- name    : FaginSpectra.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:47.99142+00:00
-- url     : https://prove2.me/theorems/799b407a-b69d-5a3c-bc73-467d420b20ed
-- title:
--   Lemma 28: every spectrum is recognized by a one-tape DTM in tape $2^{kl}$
-- statement:
--   For every spectrum $A$ there is a constant $k$ such that $A$ is recognized by a one-tape deterministic Turing machine in tape $l\mapsto2^{kl}$.
--
--   Differences from the source:
--   - encoding: M accepts w within space s if for some positive integer n display (2) holds and all head positions are ≤ s (p. 50) → AcceptsWithinSpace allows n = 0 moves; reason: differs only for a machine with q₀ = q_A, which accepts every word; such a set is also recognized in tape 1 by a machine moving once to q_A, so no recognizable class changes
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Lemma 28, p. 69 (PDF 28)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic
import Definitions.hex_81.hex_8d.Def_FaginSpectra_TM
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Lemma 28 (p. 69, PDF 28). For every spectrum `A` there is a constant `k` such that `A` is
recognized by a one-tape deterministic Turing machine in tape `l ↦ 2^{kl}`. -/
theorem lemma_28 (A : Set ℕ+) (hA : IsSpectrum A) :
    ∃ k : ℕ, DRecTape1 (numLang A) (fun l => 2 ^ (k * l)) := by sorry

end FaginSpectra
