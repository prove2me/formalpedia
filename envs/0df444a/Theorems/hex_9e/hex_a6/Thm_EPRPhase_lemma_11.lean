-- Prove2me | Theorems.hex_9e.hex_a6.Thm_EPRPhase_lemma_11
-- name    : EPRPhase.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:46.836484+00:00
-- url     : https://prove2.me/theorems/9ea6a4a9-44e0-5043-9461-c0db3151e3ca
-- title:
--   Lemma 11 — there are exactly 20 arrangements of the energy levels of $K$
-- statement:
--   Lemma 11. There are exactly 20 unique arrangements of the energy levels of $K$: weak orderings (degeneracies allowed) of one singlet and three indistinguishable triplet energy levels, counted up to permutations of the triplets.
--
--   Differences from the source:
--   - encoding: arrangement (weak ordering of one singlet and three indistinguishable triplet levels) → rank functions Fin 4 → Fin 4 with initial-segment image, modulo permutations of Fin 4 fixing the singlet 0; the count is Nat.card; reason: weak orderings correspond bijectively to such rank functions
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Lemma 11, p. 19

import Mathlib
import Definitions.hex_5b.hex_e6.Def_EPRPhase_Arrangement

namespace EPRPhase

/-- Lemma 11 (arXiv:2604.13026v1, Lemma 11, p. 19; proof in Appendix D, p. 47). There are exactly
20 unique arrangements of the energy levels of `K`.

An arrangement is a weak ordering (degeneracies allowed) of the four energy levels of `K` (one
singlet, three indistinguishable triplets), two weak orderings being the same arrangement when they
differ by a permutation of the triplet levels.

**Formalization Note** A weak ordering of the levels `Fin 4` (`0` the singlet) is its rank function
with an initial-segment image (`WeakOrderRank`); `Arrangement` is the quotient by permutations of
`Fin 4` fixing `0` (the triplets are indistinguishable, the singlet is distinguished). -/
theorem lemma_11 : Nat.card Arrangement = 20 := by sorry

end EPRPhase
