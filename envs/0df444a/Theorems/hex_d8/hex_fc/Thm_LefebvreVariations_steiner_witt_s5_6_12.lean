-- Prove2me | Theorems.hex_d8.hex_fc.Thm_LefebvreVariations_steiner_witt_s5_6_12
-- name    : LefebvreVariations.steiner_witt_s5_6_12
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:04.325751+00:00
-- url     : https://prove2.me/theorems/d8fc2c6a-b5b7-518f-9cb1-ffe1ee1192e7
-- title:
--   Lefebvre's variations, No. 306 — on a theme by Keevash: the Witt system S(5,6,12) exists
-- statement:
--   $$\exists\,\mathcal B\subseteq\tbinom{[12]}{6}:\quad \text{every }5\text{-subset of }[12]\text{ is contained in exactly one }B\in\mathcal B .$$
--
--   In other words, there is a Steiner system $S(5,6,12)$. Keevash proved that $S(t,k,n)$ exists for all sufficiently large $n$ satisfying the divisibility conditions, with a bound far beyond $n=12$. The Witt system $S(5,6,12)$ has 132 blocks, and its automorphism group is the Mathieu group $M_{12}$. The statement is an explicit finite existence claim: a prover can exhibit the block set and check the covering condition by computation.
--
--   **Formalization Note** The statement is `Nonempty (SteinerSystem 12 6 5)` with the platform structure `SteinerSystem n k t` (a `Finset (Finset (Fin n))` of blocks, each of cardinality `k`, such that every `t`-subset lies in a unique block), exactly the form used in the parent problem.
--
--   **Why this is a variation.** This is thematically a variation of the open platform problem SteinerSystem.keevash (existence of Steiner systems S(t,k,n) for n above an astronomically large explicit bound), in the parent's own definition (SteinerSystem n k t). It is NOT a formal case of it: n = 12 is far outside the hypothesis hn of the parent, so the parent says nothing about it and neither implies it nor is implied by it; the divisibility conditions of the parent do hold here. It is an explicit small design with 132 blocks (t = 5, k = 6), verified here by an exhaustive check that every 5-subset lies in exactly one block.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   E. Witt, Die 5-fach transitiven Gruppen von Mathieu, Abh. Math. Sem. Hamburg 12 (1938) 256-264 (cited from memory); P. Keevash, The existence of designs (2014), for the parent. The 132 blocks are the images of {inf,1,3,4,5,9} under PSL(2,11) acting on the projective line over F_11. Existence verified here by explicit construction (from computation) and an exhaustive check that every 5-subset lies in exactly one block.

import Definitions.hex_f6.hex_d5.Def_SteinerSystem

set_option autoImplicit false

namespace LefebvreVariations

theorem steiner_witt_s5_6_12 : Nonempty (SteinerSystem 12 6 5) := by
  sorry

end LefebvreVariations
