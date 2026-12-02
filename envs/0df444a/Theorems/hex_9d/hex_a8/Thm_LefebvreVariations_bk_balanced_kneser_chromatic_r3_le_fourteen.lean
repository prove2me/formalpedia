-- Prove2me | Theorems.hex_9d.hex_a8.Thm_LefebvreVariations_bk_balanced_kneser_chromatic_r3_le_fourteen
-- name    : LefebvreVariations.bk_balanced_kneser_chromatic_r3_le_fourteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T08:02:52.214662+00:00
-- url     : https://prove2.me/theorems/9da8265b-451a-4254-b43d-69ce0a25ab23
-- title:
--   Lefebvre's variations, No. 356 — on a theme by Alipour and Jafari: the balanced generalized Kneser graph with intersection threshold 3 has chromatic number at most 14
-- statement:
--   For every integer $n\ge 4$,
--   $$\chi(G_{n,3}) \le 14 .$$
--
--   Here $G_{n,r}=KG(2n,n,r)$ is the graph whose vertices are the $n$-subsets of $\{1,\dots,2n\}$, two distinct subsets being adjacent when they share fewer than $r$ elements. A proper colouring is a partition of the $n$-subsets into families any two members of which share at least $r$ elements.
--
--   This is the upper half of the bounds $10\le\chi(G_{n,3})\le 14$ of Alipour and Jafari (the fourteen-colour construction goes back to Balogh, Cherkashin and Kiselev, via the Fano plane). The lower bound is not part of this statement.
--
--   **Formalization Note** Uses the platform definitions `BalancedKneser.KG` and `BalancedKneser.Gnr` (`Definitions.Def_BalancedKneser_KG`): vertices are the `k`-subsets of `Fin N`, two distinct ones adjacent when their intersection has fewer than `r` elements, and `Gnr n r = KG (2 * n) n r`. The chromatic number is the Mathlib `SimpleGraph.chromaticNumber`, valued in `ℕ∞`.
--
--   **Why this is a variation.** This varies Theorem 1.2 of Alipour and Jafari (arXiv:2611.04486), the open platform theorem BalancedKneser.theorem_1_2. It is the upper-bound half of the claim 10 <= chi(G_{n,3}) <= 14 for n >= 4 (upper bound only; the parent also asserts the lower bound 10, the equality chi(G_{n,2}) = 6 and chi(G_{4,3}) = 14), hence strictly weaker. Truth: the Fano-plane colouring (attributed to Balogh, Cherkashin and Kiselev) is written out in the paper's Section 4.1 and I re-checked it by computer for n = 4, 5; I also verified the colouring argument by hand for all n >= 4.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Alipour, S. and Jafari, A., Balanced Fair Division and Generalized Kneser Graphs, arXiv:2611.04486v1 (3 Nov 2026, unrefereed preprint), Theorem 1.2 (p. 1) and its proofs in Sections 3.4 and 4.1 (pp. 8-9), which I read: the upper bounds chi(G_{n,2}) <= 6 and chi(G_{n,3}) <= 14 and the equality chi(G_{4,3}) = 14 are proved there by explicit elementary colourings and by a clique of the 14 affine planes of F_2^3; the colouring giving 14 is attributed there to Balogh, Cherkashin and Kiselev, Coloring general Kneser graphs and hypergraphs via high-discrepancy hypergraphs, European J. Combin. 2019 (cited from memory, not read). I also re-checked the colourings and the clique by computer (n = 2..5 for r = 2, n = 4, 5 for r = 3, n = 4 clique of size 14). Independently verified: fixing 8 ground points S, two n-sets with traces T, T' on S meet in at least |T∩T'| + max(0, 8-|T|-|T'|) points, so a proper 14-colouring of the 256-vertex graph on subsets of S (found by a SAT solver and checked edge by edge) induces a proper 14-colouring of G_{n,3} for every n >= 4 (also checked directly for n = 4..7). The source is an unrefereed arXiv preprint, so the statement is checked here, not taken from the paper.

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG

set_option autoImplicit false

namespace LefebvreVariations

open BalancedKneser

theorem bk_balanced_kneser_chromatic_r3_le_fourteen :
    ∀ n : ℕ, 4 ≤ n → (Gnr n 3).chromaticNumber ≤ 14 := by
  sorry

end LefebvreVariations
