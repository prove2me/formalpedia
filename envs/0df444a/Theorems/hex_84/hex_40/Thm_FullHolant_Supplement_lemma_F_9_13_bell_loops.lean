-- Prove2me | Theorems.hex_84.hex_40.Thm_FullHolant_Supplement_lemma_F_9_13_bell_loops
-- name    : FullHolant.Supplement.lemma_F_9_13_bell_loops
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:14.688114+00:00
-- url     : https://prove2.me/theorems/84406405-6372-5f55-a91d-2eab948904e2
-- title:
--   Lemma F.9.13 (proof) — self-loops on $I$ and $Y$ vanish, two adjacent occurrences collapse to $\pm X$, doubly joined pairs evaluate to $\pm2$
-- statement:
--   Recall the ordered Bell signatures, as $2\times2$ matrices indexed by (first input, second input),
--   $$I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad Y=\begin{pmatrix}0&1\\-1&0\end{pmatrix},$$
--   with $Y^{\mathsf T}=-Y$. In $K$-coordinates every edge carries $X$. For $b\in\{I,Y\}$:
--   1. **Self-loops vanish.** Closing the two inputs of one $b$-vertex by an $X$ edge gives $\sum_{a,c}b(a,c)X(a,c)=0$.
--   2. **Two vertices sharing one edge collapse to an $X$ edge.** Joining a $b$-vertex to another $b$-vertex through one $X$ edge gives the binary $bXb'$, where $b'$ is $b$ or $b^{\mathsf T}$ according to the orientation. One has
--   $$IXI=X,\qquad YXY=X,\qquad YXY^{\mathsf T}=Y^{\mathsf T}XY=-X .$$
--   3. **Two vertices sharing both edges form a component of known value.** Closing both pairs of inputs gives the scalar $\operatorname{tr}(bXb'X)$:
--   $$\operatorname{tr}(IXIX)=2,\qquad\operatorname{tr}(YXYX)=2,\qquad\operatorname{tr}(YXY^{\mathsf T}X)=-2 .$$
--
--   These are the local simplifications in the proof of Lemma F.9.13 after occurrence reduction has left at most two $I$- or $Y$-vertices. A self-loop makes the instance zero. Adjacent occurrences merge into an $X$ edge up to a recorded sign, and a doubly connected pair is a closed component with a known scalar. The remaining Bell vertices may therefore be assumed disjoint.
--
--   **Formalization Note.** Matrices are written with `!![…]` over `Fin 2`, with row index the first input.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13 ('For b = Y or I, a self-loop on a b-vertex has value zero, while two such vertices sharing an edge collapse to an X-edge, up to their recorded orientation signs. If they share both edges, they form a component of known scalar value.'), p.F-67 (PDF p.85).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_13_bell_loops :
    -- self-loops on I and Y vanish
    (∑ a : Fin 2, ∑ b : Fin 2, !![(1 : ℂ), 0; 0, 1] a b * !![(0 : ℂ), 1; 1, 0] a b = 0) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, !![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; 1, 0] a b = 0) ∧
    -- two vertices sharing one edge collapse to an X edge, up to orientation signs
    (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] = !![(0 : ℂ), 1; 1, 0]) ∧
    (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] = !![(0 : ℂ), 1; 1, 0]) ∧
    (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * (!![(0 : ℂ), 1; -1, 0]).transpose =
      -!![(0 : ℂ), 1; 1, 0]) ∧
    ((!![(0 : ℂ), 1; -1, 0]).transpose * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] =
      -!![(0 : ℂ), 1; 1, 0]) ∧
    -- two vertices sharing both edges form a closed component of value ±2
    Matrix.trace (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] *
      !![(0 : ℂ), 1; 1, 0]) = 2 ∧
    Matrix.trace (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] *
      !![(0 : ℂ), 1; 1, 0]) = 2 ∧
    Matrix.trace (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * (!![(0 : ℂ), 1; -1, 0]).transpose *
      !![(0 : ℂ), 1; 1, 0]) = -2 := by sorry

end FullHolant.Supplement
