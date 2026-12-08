-- Prove2me | Theorems.hex_c0.hex_46.Thm_FaginSpectra_theorem_9
-- name    : FaginSpectra.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:06.66461+00:00
-- url     : https://prove2.me/theorems/c046b1f7-3e64-5381-8196-69505e236ad8
-- title:
--   Theorem 9: $\mathrm{NP}_1=\mathrm P_1$ iff $\mathrm{BIN}\subseteq\mathrm P_1$
-- statement:
--   The following are equivalent: (1) $\mathrm{NP}_1=\mathrm P_1$; (2) every member of BIN (as a set of binary numerals) is in $\mathrm P_1$.
--
--   Differences from the source:
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
--   - encoding: a set of positive integers, always represented in binary notation (p. 49) → X : Set ℕ+ as the language numLang X ⊆ List Bool of binary representations without leading zeros, most significant digit first (false = 0, true = 1); complements of number sets in ℕ+; reason: Lean convention; the paper's own identification
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 9, p. 59 (PDF 18)

import Definitions.hex_5a.hex_98.Def_FaginSpectra_BIN
import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 9 (p. 59, PDF 18). `NP₁ = P₁` iff `BIN ⊆ P₁`. -/
theorem theorem_9 : NP1eqP1 ↔ ∀ X ∈ BIN, P1 (numLang X) := by sorry

end FaginSpectra
