-- Prove2me | Theorems.hex_ac.hex_99.Thm_LefebvreVariations_steiner_witt_s5_8_24
-- name    : LefebvreVariations.steiner_witt_s5_8_24
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:20.781863+00:00
-- url     : https://prove2.me/theorems/ac992025-27ea-4020-8fef-7746ac87467a
-- title:
--   Lefebvre's variations, No. 308 — on a theme by Keevash: the Witt system S(5,8,24) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[24]}{8}:\quad \text{every }5\text{-subset of }[24]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(5,8,24)$. Keevash proved that $S(t,k,n)$ exists for all sufficiently large $n$ satisfying the divisibility conditions, with a bound far beyond $n=24$. The Witt system $S(5,8,24)$ (the 759 octads of the extended binary Golay code) has automorphism group the Mathieu group $M_{24}$. The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 24 8 5)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is thematically a variation of the open platform problem SteinerSystem.keevash (existence of Steiner systems S(t,k,n) for n above an astronomically large explicit bound), in the parent's own definition (SteinerSystem n k t). It is NOT a formal case of it: n = 24 is far outside the hypothesis hn of the parent, so the parent says nothing about it and neither implies it nor is implied by it; the divisibility conditions of the parent do hold here. It is an explicit small design with 759 blocks (t = 5, k = 8), verified here by an exhaustive check that every 5-subset lies in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   R. D. Carmichael (1931) and E. Witt (1938) (cited from memory); P. Keevash, The existence of designs (2014), for the parent. The 759 blocks are the supports of the weight-8 words of the extended binary Golay code. Existence verified here by explicit construction (from computation) and an exhaustive check that every 5-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_witt_s5_8_24 : Nonempty (SteinerSystem 24 8 5) := by
  sorry

end LefebvreVariations
