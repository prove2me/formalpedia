-- Prove2me | Theorems.hex_4d.hex_2a.Thm_Antidistinguishability_gerzon_rank9_tail_cs
-- name    : Antidistinguishability.gerzon_rank9_tail_cs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:47:06.339932+00:00
-- url     : https://prove2.me/theorems/4d2ad84c-c24a-5fe7-9d25-6d68ca817790
-- title:
--   Gerzon Rank-9 Eight-Block Variance Inequality ($8\sum_{j=2}^9 \nu_j^2 \ge (S - \nu_1)^2$)
-- statement:
--   Let $S, \nu_1, \dots, \nu_9 \in \mathbb{Z}$ satisfy $S - \nu_1 = \sum_{j=2}^9 \nu_j$, modeling the nine nonzero eigenvalues of the entrywise-squared Gram matrix $M_3 = G \circ \overline{G}$ constrained by Gerzon's bound $\mathrm{rank}(M_3) \le \dim_{\mathbb{R}} \mathcal{H}_3(\mathbb{C}) = 9$. Then:
--
--   $$(S - \nu_1)^2 \;\le\; 8 \sum_{j=2}^9 \nu_j^2.$$
--
--   This exact Cauchy-Schwarz bound on the remaining eight Gerzon modes is the geometric engine that breaks the Johnston-Russo-Sikora pairwise overlap threshold for every $n \ge 10$, while explaining why the window $n \in \{6, 7, 8, 9\}$ remains geometrically open.
--
--   **Formalization Note** Constructive 28-term sum-of-squares proof over `Int` with zero `Classical.choice` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L360-L414

theorem Antidistinguishability.gerzon_rank9_tail_cs (S nu1 nu2 nu3 nu4 nu5 nu6 nu7 nu8 nu9 : Int)
    (hS : S - nu1 = nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9) :
    (S - nu1) * (S - nu1) ≤
      8 * (nu2 * nu2 + nu3 * nu3 + nu4 * nu4 + nu5 * nu5 +
           nu6 * nu6 + nu7 * nu7 + nu8 * nu8 + nu9 * nu9) := by sorry
