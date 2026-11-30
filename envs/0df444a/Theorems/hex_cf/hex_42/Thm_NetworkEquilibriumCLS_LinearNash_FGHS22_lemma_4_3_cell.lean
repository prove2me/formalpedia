-- Prove2me | Theorems.hex_cf.hex_42.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cell
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cell
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:12.89248+00:00
-- url     : https://prove2.me/theorems/cf424cdb-678a-5690-a9f3-d7b23211cb6f
-- title:
--   Squares passing the label check contain no 0.01-KKT point
-- statement:
--   Let $N\in\mathbb Z$ and let $[X,X+1]\times[Y,Y+1]\subseteq[0,N]^2$ be a small square of the grid. Its four corners carry labels $p_{00},p_{01},p_{10},p_{11}$, each a colour (value regime) and an arrow. The bicubic square has, at the corner $(X+i, Y+j)$, the value of the colour of $p_{ij}$ at that grid point and the gradient $-\tfrac12\cdot$ (arrow of $p_{ij}$).
--
--   If the labels pass the position-free check `labCheck`, with boundary flags recording whether $X=0$, $X+1=N$, $Y=0$, $Y+1=N$, then the square contains no $\varepsilon$-KKT point of minimisation on $[0,N]^2$, for $\varepsilon=1/100$ in the $\ell_\infty$ form.
--
--   The check requires that the square is symmetric to one of the four groups of FGHS22 §4.3, that each touched boundary edge is symmetric to one of the boundary cases (i)–(iii), and that the arrows at the domain corners point inside.
--
--   This is the analytic half of Lemma 4.3. It combines the group lemmas, the symmetry lemma and the boundary lemma of the source.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 4.3, proof of Lemma 4.3 (pp. 42–49)

import Mathlib
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
theorem lemma_4_3_cell (N X Y : ℤ) (p00 p01 p10 p11 : Colour × Arrow) (hX0 : 0 ≤ X) (hXN : X + 1 ≤ N)
    (hY0 : 0 ≤ Y) (hYN : Y + 1 ≤ N)
    (h : labCheck p00 p01 p10 p11 (decide (X = 0)) (decide (X + 1 = N)) (decide (Y = 0))
      (decide (Y + 1 = N)) = true) :
    CellNoKKT ⟨ptCorner p00 N X Y, ptCorner p01 N X (Y + 1), ptCorner p10 N (X + 1) Y,
      ptCorner p11 N (X + 1) (Y + 1)⟩ X Y N := by sorry
end NetworkEquilibriumCLS.LinearNash.FGHS22
