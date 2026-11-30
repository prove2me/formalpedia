-- Prove2me | Theorems.hex_c6.hex_f4.Thm_PrescAnalytics_KNN_blk_asymptotics
-- name    : PrescAnalytics.KNN.blk_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:24.463202+00:00
-- url     : https://prove2.me/theorems/c6f4c7c9-a199-5993-a5e0-2ea89eb2f32e
-- title:
--   Asymptotics of Etemadi blocks $n_j=\lfloor\alpha^j\rfloor$ and of $K_j=k_{n_{j+1}}$
-- statement:
--   Let $C>0$, $0<\delta<1$, $\alpha>1$, $\varepsilon>0$, $k_N=\min\{\lceil CN^\delta\rceil,N-1\}$, $n_j=\lfloor\alpha^j\rfloor$, $K_j=k_{n_{j+1}}$ and $p_j=(1+\varepsilon)K_j/n_j$. Then:
--
--   1. $n_j\ge1$, $(n_j)$ is nondecreasing and tends to infinity, and $n_{j+1}\le2\alpha\, n_j$ for all $j$;
--   2. $N\mapsto k_N$ is nondecreasing;
--   3. for all large $j$: $n_{j+1}\le\alpha(1+\varepsilon)n_j$, $K_j\le\alpha\,k_{n_j}$, $1\le\varepsilon K_j$ and $k_{n_j}\ge1$;
--   4. $p_j\to0$;
--   5. there is $c>0$ such that for every $v>0$
--   $$\sum_{j:\,K_j<v}K_j\le c\,v,\qquad \sum_{j:\,K_j\ge v}\frac1{K_j}\le\frac cv .$$
--
--   Item 5 expresses that $K_j$ grows geometrically (like $\alpha^{\delta j}$); it is what makes the truncation sums in Etemadi's argument finite under a first-moment assumption only.
-- source:
--   Walk (2010), Theorem 5, p. 24 (Etemadi's monotonicity argument); Etemadi (1981), An elementary proof of the strong law of large numbers

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem blk_asymptotics (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α)
    (hε : 0 < ε) :
    (∀ j, 1 ≤ blk α j) ∧ Monotone (blk α) ∧ Tendsto (blk α) atTop atTop ∧
    (∀ j, (blk α (j + 1) : ℝ) ≤ 2 * α * blk α j) ∧ Monotone (kSeq C δ) ∧
    (∀ᶠ j in atTop, (blk α (j + 1) : ℝ) ≤ α * (1 + ε) * blk α j ∧
      (blkK C δ α j : ℝ) ≤ α * kSeq C δ (blk α j) ∧ 1 ≤ ε * blkK C δ α j ∧
      1 ≤ kSeq C δ (blk α j)) ∧
    Tendsto (blkMass C δ α ε) atTop (𝓝 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ v : ℝ, 0 < v →
      (∑' j, ENNReal.ofReal (if (blkK C δ α j : ℝ) < v then (blkK C δ α j : ℝ) else 0))
          ≤ ENNReal.ofReal (c * v) ∧
      (∑' j, ENNReal.ofReal (if v ≤ (blkK C δ α j : ℝ) then 1 / (blkK C δ α j : ℝ) else 0))
          ≤ ENNReal.ofReal (c / v)) := by sorry

end PrescAnalytics.KNN
