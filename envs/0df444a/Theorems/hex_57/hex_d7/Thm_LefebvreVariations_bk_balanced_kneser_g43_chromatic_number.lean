-- Prove2me | Theorems.hex_57.hex_d7.Thm_LefebvreVariations_bk_balanced_kneser_g43_chromatic_number
-- name    : LefebvreVariations.bk_balanced_kneser_g43_chromatic_number
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:59:04.246864+00:00
-- url     : https://prove2.me/theorems/57d7b90a-3fb1-43bd-860c-ad7dd2ec5a39
-- title:
--   Lefebvre's variations, No. 355 — on a theme by Alipour and Jafari: the balanced Kneser graph on the 4-subsets of an 8-set with intersections below 3 has chromatic number 14
-- statement:
--   $$\chi(G_{4,3}) = 14 .$$
--
--   Here $G_{n,r}=KG(2n,n,r)$ is the graph whose vertices are the $n$-subsets of $\{1,\dots,2n\}$, two distinct subsets being adjacent when they share fewer than $r$ elements. So $G_{4,3}$ has the $70$ four-subsets of an $8$-set as vertices, with $A\sim B$ exactly when $|A\cap B|\le 2$.
--
--   This is the smallest case $n=4$ of the balanced generalized Kneser graphs of Alipour and Jafari, where $\chi(G_{n,3})$ is shown to lie between $10$ and $14$ for all $n\ge4$, with equality to $14$ at $n=4$. This statement is only that equality.
--
--   **Formalization Note** Uses the platform definitions `BalancedKneser.KG` and `BalancedKneser.Gnr` (`Definitions.Def_BalancedKneser_KG`): vertices are the `k`-subsets of `Fin N`, two distinct ones adjacent when their intersection has fewer than `r` elements, and `Gnr n r = KG (2 * n) n r`. The chromatic number is the Mathlib `SimpleGraph.chromaticNumber`, valued in `ℕ∞`.
--
--   **Why this is a variation.** This varies Theorem 1.2 of Alipour and Jafari (arXiv:2611.04486), the open platform theorem BalancedKneser.theorem_1_2, a conjunction of three claims. It keeps only the third conjunct, the finite equality chi(G_{4,3}) = 14 at n = 4, so it is strictly weaker than the parent, which also asserts chi(G_{n,2}) = 6 for all n >= 2 and 10 <= chi(G_{n,3}) <= 14 for all n >= 4. Truth: the paper proves it by a clique of the 14 affine planes of F_2^3 together with the Fano colouring, and I re-checked both by computer; the platform formalisation of G_{n,r} matches the paper.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Alipour, S. and Jafari, A., Balanced Fair Division and Generalized Kneser Graphs, arXiv:2611.04486v1 (3 Nov 2026, unrefereed preprint), Theorem 1.2 (p. 1) and its proofs in Sections 3.4 and 4.1 (pp. 8-9), which I read: the upper bounds chi(G_{n,2}) <= 6 and chi(G_{n,3}) <= 14 and the equality chi(G_{4,3}) = 14 are proved there by explicit elementary colourings and by a clique of the 14 affine planes of F_2^3; the colouring giving 14 is attributed there to Balogh, Cherkashin and Kiselev, Coloring general Kneser graphs and hypergraphs via high-discrepancy hypergraphs, European J. Combin. 2019 (cited from memory, not read). I also re-checked the colourings and the clique by computer (n = 2..5 for r = 2, n = 4, 5 for r = 3, n = 4 clique of size 14). Independently verified exactly: the 14 affine planes of F_2^3 form a clique of size 14 in G_{4,3} (so chi >= 14), and a SAT solver finds a proper 14-colouring of its 70 vertices, checked edge by edge (so chi <= 14). The source is an unrefereed arXiv preprint, so the statement is checked here, not taken from the paper.

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG

set_option autoImplicit false

namespace LefebvreVariations

open BalancedKneser

theorem bk_balanced_kneser_g43_chromatic_number :
    (Gnr 4 3).chromaticNumber = 14 := by
  sorry

end LefebvreVariations
