-- Prove2me | Theorems.hex_9e.hex_18.Thm_SparseWinLose_theorem_6
-- name    : SparseWinLose.theorem_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:50:28.997867+00:00
-- url     : https://prove2.me/theorems/9e18b5bf-a58a-5637-b99d-7f114698ab1f
-- title:
--   Theorem 6: finding an inverse-polynomial $\varepsilon$-WSNE of a 3-sparse win–lose bimatrix game is PPAD-hard
-- statement:
--   There is a constant $c$ such that, for 3-sparse $\{0,1\}$-valued $n\times m$ bimatrix games and $N=\max(n,m)$, finding an $N^{-c}$-well-supported Nash equilibrium is PPAD-hard: every problem of PPAD reduces to it by a polynomial-time search reduction.
--
--   Differences from the source:
--   - reading: "ε ∈ O(1/poly(n))" → $\exists c\in\mathbb N$ with $\varepsilon=1/N^c$; reason: "it is PPAD-hard to find a O(1/n^17)-WSNE" (PDF 22) and the abstract's "inverse-polynomial ε"; a smaller $\varepsilon$ only shrinks the answer set
--   - encoding: the size $n$ of a zero-one bimatrix game → $N=\max(n,m)$ for an $n\times m$ game, $n,m\ge1$; reason: instances are rectangular (the simulations change the shape); $n+m$ would be polynomially equivalent
--   - encoding: games and equilibria over the reals; PPAD-hardness undefined in the paper → rational games and answers coded by the published encRatMatrix / encRatVec / encRatRect; PPAD-hardness is CEPolytopeHard.PPADHard (every PPAD problem reduces by a polynomial-time search reduction); reason: Lean convention for search problems on bit strings; rational games have rational equilibria, so no instance changes
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

/-- **Theorem 6** (arXiv:2602.18380v2, Theorem 6, p. 20 (PDF 22)): "It is PPAD-hard to find an ε-WSNE
for ε ∈ O(1/poly(n)) for a zero-one bimatrix game that is 3-sparse."

There is a constant `c` such that finding an `N^{-c}`-WSNE of a 3-sparse `{0, 1}`-valued `n × m`
bimatrix game, `N = max n m`, is PPAD-hard: every PPAD problem reduces to `SparseWinLoseWSNE c` by a
polynomial-time search reduction.

**Formalization Note** "ε ∈ O(1/poly(n))" is read as "for some inverse polynomial": `∃ c`,
`ε = N^{-c}` (p. 20 (PDF 22): "it is PPAD-hard to find a O(1/n^17)-WSNE"; abstract: "for
inverse-polynomial ε"). A smaller `ε` only shrinks the answer set, so hardness at `N^{-c}` gives
hardness for every smaller approximation. The size parameter is `N = max n m`; instances are
rectangular, as the simulations produce. -/
theorem theorem_6 : ∃ c : ℕ, CEPolytopeHard.PPADHard (SparseWinLoseWSNE c) := by sorry

end SparseWinLose
