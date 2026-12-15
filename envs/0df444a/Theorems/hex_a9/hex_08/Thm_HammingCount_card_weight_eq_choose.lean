-- Prove2me | Theorems.hex_a9.hex_08.Thm_HammingCount_card_weight_eq_choose
-- name    : HammingCount.card_weight_eq_choose
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:34:05.098565+00:00
-- url     : https://prove2.me/theorems/a908335f-1a58-525d-94a2-989e1d63af71
-- title:
--   The number of bit strings of Hamming weight k is n choose k
-- statement:
--   **Counting bit strings of a given weight.** For natural numbers $n$ and $k$, the number of
--   length-$n$ bit strings with exactly $k$ ones is $\binom{n}{k}$:
--
--   $$\#\{x \in \{0,1\}^n : |x| = k\} = \binom{n}{k},$$
--
--   where $|x|$ denotes the Hamming weight. This is the basic enumerative fact underlying every
--   weight-based counting argument on the Boolean cube, and it is what connects a constraint on the
--   measured weight of a bit string to a binomial coefficient.
--
--   **Formalization Note** Bit strings are the computational-basis index set `Qubits n = Fin n → Bool`
--   and $|x|$ is `QAlgorithms.hammingWeight`. The count is the cardinality of a `Finset.filter` over the
--   universe. The proof is a bijection onto the subsets of `Fin n` of size $k$.
-- source:
--   Derived statements, proved here. Counting on the Boolean cube: the exact number of bit strings of a given Hamming weight, and the entropy bound on the number of low-weight strings. Submitted as the counting ingredients of the complementary-coin concentration bound (Gottesman, Lo, Lutkenhaus, Preskill, arXiv:quant-ph/0212066v3, p.11, Lemma 1), stated on the mission's own bit-string definitions.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms

namespace HammingCount

theorem card_weight_eq_choose (n k : ℕ) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x = k).card
      = n.choose k := by sorry

end HammingCount
