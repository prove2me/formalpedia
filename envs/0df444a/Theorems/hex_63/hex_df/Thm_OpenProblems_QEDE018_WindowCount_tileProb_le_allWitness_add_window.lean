-- Prove2me | Theorems.hex_63.hex_df.Thm_OpenProblems_QEDE018_WindowCount_tileProb_le_allWitness_add_window
-- name    : OpenProblems.QEDE018.WindowCount.tileProb_le_allWitness_add_window
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:30:05.891376+00:00
-- url     : https://prove2.me/theorems/63df43f3-b16f-55ce-8626-2e17e9993ebe
-- title:
--   Union bound over window partitions
-- statement:
--   Let $P_c(n)$ be the probability that $n$ uniformly random Wang tiles over $[c]$ tile $\mathbb Z^2$ (`tileProb` of QED-E018) and $Q_c(n,K)$ the probability that they have an injective periodic witness of size at most $K$ (`witProb`). Let $P_m=(m+1)^{2\lfloor\sqrt m\rfloor}$ (an upper bound for the number of partitions of $m$). For a radius $R\ge1$ put $M=(2R+1)^2$, $\eta=\log M/R$ and $D_m=\lfloor\eta m\rfloor$; the *stratum weight* is $$\operatorname{st}(\lambda,c,m,D,e)=P_m\,\lambda^m\bigl((8m)^{17}c^2\bigr)^D\Bigl(\frac{(8m)^{12}}{\sqrt c}\Bigr)^e,$$ and the *window bound* is $$W(\lambda,c,R)=\sum_{m=1}^{M}\Bigl(\mathbf 1_{D_m\ge1}\sum_{e=0}^{4m}\operatorname{st}(\lambda,c,m,D_m,e)+\sum_{e=2}^{4m}\operatorname{st}(\lambda,c,m,0,e)\Bigr).$$ Finally $\operatorname{radius}(c)=\lceil c^{1/100}\rceil$.
--
--   For $c\ge1$, $R\ge1$, $\lambda\ge0$ and $n\le\lambda c^2$,
--   $$P_c(n)\le Q_c(n,n)+W(\lambda,c,R).$$
--
--   Proof idea: in any tiling choose among the squares $[-i,i]^2$, $i\le R$, one with few labels appearing only on its outer layer, then apply the square lemma and a union bound over supports and admissible partitions.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window

namespace OpenProblems.QEDE018.WindowCount
open scoped BigOperators
theorem tileProb_le_allWitness_add_window (c n R : ℕ) (hc : 1 ≤ c)
    (hR : 1 ≤ R) (l : ℝ) (hl : 0 ≤ l) (hn : (n : ℝ) ≤ l * (c : ℝ) ^ 2) :
    tileProb c n ≤ witProb c n n + windowBound l c R := by sorry
end OpenProblems.QEDE018.WindowCount
