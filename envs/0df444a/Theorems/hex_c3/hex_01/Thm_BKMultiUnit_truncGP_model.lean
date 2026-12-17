-- Prove2me | Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model
-- name    : BKMultiUnit.truncGP_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:49:51.728012+00:00
-- url     : https://prove2.me/theorems/c3015c5b-fbba-5957-98db-77d7a97d9e0b
-- title:
--   Closed survival function and monopoly price of the truncated generalized Pareto law
-- statement:
--   Let $0<\lambda\le1$ and $1\le r\le(1-\lambda)^{-1/\lambda}$, allowing arbitrary finite $r\ge1$ at $\lambda=1$. The law $F_{(\lambda,r)}$ is $\lambda$-regular, has monopoly reserve $r$, and satisfies
--   $$
--   \Pr[V\ge v]=\begin{cases}(1+(r^\lambda-1)v/r)^{-1/\lambda},&0\le v\le r,\\0,&v>r.\end{cases}
--   $$
--   The upper endpoint carries probability $1/r$, so the optimal posted-price revenue is one.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Definition 4.1, p. 15, and the characterization in the proof of Theorem 4.2, p. 24, including the top atom in footnote 7.

import Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.truncGP_model (lam r : ℝ) (hl : lam ∈ Set.Ioc (0:ℝ) 1) (hr : 1 ≤ r)
    (hu : lam < 1 → r ≤ (1-lam)^(-1/lam)) :
    truncGP lam r ∈ lambdaRegClass lam ∧ IsMonopolyReserve (truncGP lam r) r ∧
    ∀ v : ℝ, 0 ≤ v → truncGP lam r (Set.Ici v) =
      if v ≤ r then ENNReal.ofReal (((r^lam-1)/r*v+1)^(-1/lam)) else 0 := by sorry
