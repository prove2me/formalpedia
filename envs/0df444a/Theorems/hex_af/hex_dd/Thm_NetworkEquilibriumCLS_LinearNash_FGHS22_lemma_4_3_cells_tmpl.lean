-- Prove2me | Theorems.hex_af.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells_tmpl
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells_tmpl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:09.8355+00:00
-- url     : https://prove2.me/theorems/afdd712d-1c32-58ba-ad98-f679b0d3fcfa
-- title:
--   Lemma 4.3, template squares: cells inside a non-labyrinth big square pass the check
-- statement:
--   Let $((S,P),C)$ be a valid abstract instance of Either-Solution(End-of-Line, Iter), with the FGHS22 grid construction on $\{0,\dots,N\}^2$, big squares of side $K$, and $V=2^n$ big squares per side. Consider the small square $[X,X+1]\times[Y,Y+1]$ with $X=b_xK+i$, $Y=b_yK+j$, where $0\le b_x,b_y<V$ and $i,j\ge0$ are local coordinates in the big square $B(b_x+1,b_y+1)$. Assume the small square does not lie in a solution region. Assume moreover that all four corners lie in the same big square: $i+1<K$, or $i+1=K$ and $b_x+1=V$ (the right edge of the domain), and likewise for $j$. Assume also that $B(b_x+1,b_y+1)$ is not a PLS-labyrinth (types $G1$–$G7$, $O1$–$O7$, $E1$, $E2$, $S$). Then the colour/arrow labels of its four corners pass the position-free check `labCheck`, with the boundary flags $X=0$, $X+1=N$, $Y=0$, $Y+1=N$.
--
--   This covers the squares obtained from the stretched templates of Figures 8–12.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.1 (construction) and Section 4.3, proof of Lemma 4.3 (p. 42)

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem lemma_4_3_cells_tmpl (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V)) (hj : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V))
    (ht : I.bigType (bx + 1) (by' + 1) ≠ .LA ∧ I.bigType (bx + 1) (by' + 1) ≠ .LB)
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
