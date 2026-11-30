-- Prove2me | Theorems.hex_59.hex_91.Thm_LefebvreVariations_steiner_quadruple_system_fourteen
-- name    : LefebvreVariations.steiner_quadruple_system_fourteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:30:11.353631+00:00
-- url     : https://prove2.me/theorems/5991c432-c496-4f7f-a4ee-b1b62792e3af
-- title:
--   Lefebvre's variations, No. 300 — on a theme by Hanani: a Steiner quadruple system S(3,4,14) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[14]}{4}:\quad \text{every }3\text{-subset of }[14]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(3,4,14)$. Hanani (1960) proved that a Steiner quadruple system $S(3,4,n)$ exists exactly when $n\equiv 2,4 \pmod 6$; $n=14$ gives a system with 91 blocks, and four non-isomorphic ones are known. The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 14 4 3)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is the instance n = 14 of the open platform problem SteinerSystem.quadruple_existence (Nonempty (SteinerSystem n 4 3) iff 4 <= n and n % 6 in {2,4}), in the parent's own definition: it is the (<-) direction at n = 14, so it is a formal special case of that statement and is implied by it, while being a finite, explicit existence claim (91 blocks) that can be settled by exhibiting the design. The design was verified here by an exhaustive check that all C(14,3) triples lie in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   H. Hanani, On quadruple systems, Canad. J. Math. 12 (1960) 145-157 (cited from memory); four non-isomorphic S(3,4,14) are known (cited from memory: Mendelsohn and Hung 1972). Existence verified here by an exact-cover (CP-SAT) search and an exhaustive check that every 3-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_quadruple_system_fourteen : Nonempty (SteinerSystem 14 4 3) := by
  sorry

end LefebvreVariations
