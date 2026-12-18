-- Prove2me | Theorems.hex_bc.hex_23.Thm_SparseWinLose_wsne_reduces_ne
-- name    : SparseWinLose.wsne_reduces_ne
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:48.557641+00:00
-- url     : https://prove2.me/theorems/bc232f9d-0b8b-51ef-92cc-670fb74eee00
-- title:
--   Lemma 1: WSNE of sparse win-lose games reduces to NE
-- statement:
--   This is Lemma 1 of the paper (Chen–Deng–Teng, Lemma 3.2), specialised to 3-sparse win–lose games and packaged as a polynomial-time search reduction.
--
--   For a bimatrix game $(A,B)$ with $A,B\in\{0,1\}^{n\times m}$ write $N=\max(n,m)$. Fix $c\in\mathbb N$. Then the problem
--
--   > given a 3-sparse $\{0,1\}$-valued game $(A,B)$, find an $N^{-c}$-well-supported Nash equilibrium
--
--   reduces in polynomial time to the problem
--
--   > given a 3-sparse $\{0,1\}$-valued game $(A,B)$, find an $N^{-(2c+3)}$-Nash equilibrium.
--
--   That is, there are polynomial-time maps $f$ (on instances) and $g$ (on instance–answer pairs) such that $f$ sends every valid instance to a valid instance, and for **every** $N^{-(2c+3)}$-NE $(x,y)$ of the game $f(A,B)$, $g$ returns an $N^{-c}$-WSNE of $(A,B)$.
--
--   Lemma 1 states that in a game with payoffs in $[0,1]$, an $(\varepsilon^2/8)$-NE can be turned into an $\varepsilon$-WSNE in polynomial time. With $\varepsilon=N^{-c}$ and $N\ge2$,
--   $$
--   N^{-(2c+3)}\le \frac{N^{-2c}}{8}=\frac{\varepsilon^2}{8},
--   $$
--   so the exponent $2c+3$ suffices. This is exactly the step "Applying Lemma 1 then immediately gives us a lower bound for ε-NE as well" that derives Corollary 1 from Theorem 6.
--
--   **Formalization Note** Instances and answers are the binary codes of `SparseWinLoseWSNE c` and `SparseWinLoseNE (2c+3)`; reductions are `CardinalMatching.SearchReduces`.
-- source:
--   arXiv:2602.18380v2 (Batziou-Fearnley-Ghosh-Savani), Lemma 1, p. 4 (PDF 6), citing Chen-Deng-Teng [8, Lemma 3.2]; used for Corollary 1, p. 20 (PDF 22).

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose
theorem wsne_reduces_ne (c : ℕ) :
    CardinalMatching.SearchReduces (SparseWinLoseWSNE c) (SparseWinLoseNE (2 * c + 3)) := by sorry
end SparseWinLose
