-- Prove2me | Theorems.hex_9a.hex_24.Thm_AHU_NPComplete_theorem_10_1
-- name    : AHU.NPComplete.theorem_10_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:25.337148+00:00
-- url     : https://prove2.me/theorems/9a245993-8941-5963-a2d4-6c9c22e17547
-- title:
--   Theorem 10.1 (Savitch): an NDTM of constructible space complexity S(n) has an equivalent DTM of space complexity O(S²(n))
-- statement:
--   If $M$ is an NDTM of constructible space complexity $S(n)$, then there is a DTM $M'$ of space complexity $O(S^2(n))$ such that $L(M)=L(M')$.
--
--   Differences from the source:
--   - encoding: k-tape Turing machines with tape symbols T ⊇ I, tapes infinite to the right (pp. 26, 365) → NDTM I: input alphabet a type I embedded injectively in T; tapes 0, …, k−1 with k ≥ 1, tape 0 the input tape; cells numbered from 0; reason: Lean convention; same machines
--   - reading: a move to the left on the leftmost cell (not specified) → the head stays on cell 0 (Dir.move L 0 = 0); reason: the book leaves the case open; any fixed convention gives the same class of machines up to a trivial simulation
--   - reading: 'constructible space complexity S(n)' and space-constructibility (pp. 368–369) → SpaceConstructible S: a DTM with unary input marks cell S(n) − 1 with a symbol that is neither blank nor input, never scanning more than S(n) cells on any tape; reason: the definition depends only on the input length; the S(n)th square from the left is cell S(n) − 1
--   - encoding: DTM M′ of space complexity O(S²(n)) (space complexity, pp. 30–31; O, p. 2) → ∃ S′, M′.DTMSpaceBound S′ (every head within the first S′(|w|) cells in every reachable ID on every input w) ∧ ∃ c N, ∀ n ≥ N, S′ n ≤ c · S n ^ 2; reason: the book's space complexity is the maximum distance scanned, defined when bounded; its O(f) allows finitely many exceptions
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 10.1, p. 370

import Mathlib
import Definitions.hex_15.hex_2b.Def_AHU_NPComplete_NDTM
import Definitions.hex_dc.hex_e6.Def_AHU_NPComplete_SpaceConstructible

namespace AHU.NPComplete

/-- Theorem 10.1 (Aho, Hopcroft & Ullman 1974, p. 370; Savitch): if `M` is an NDTM of
space-constructible space complexity `S(n)`, then there is a DTM `M'` of space complexity
`O(S²(n))` such that `L(M) = L(M')`.  `O(S²(n))` is the book's `O` (p. 2): at most `c·S(n)²` for
all but finitely many `n`. -/
theorem theorem_10_1 {I : Type} (M : NDTM I) (S : ℕ → ℕ) (hS : SpaceConstructible S)
    (hM : M.HasSpaceComplexity S) :
    ∃ M' : NDTM I, M'.IsDeterministic ∧
      (∃ S' : ℕ → ℕ, M'.DTMSpaceBound S' ∧ ∃ c N : ℕ, ∀ n ≥ N, S' n ≤ c * S n ^ 2) ∧
      M'.language = M.language := by sorry

end AHU.NPComplete
