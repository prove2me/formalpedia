-- Prove2me | Theorems.hex_89.hex_d7.Thm_LL_SPLIT_block_low_theta_arcs_rough_leaf_rough_block_energy_low_theta
-- name    : LL_SPLIT_block_low_theta_arcs_rough.leaf_rough_block_energy_low_theta
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-11T15:11:03.154255+00:00
-- url     : https://prove2.me/theorems/89d7d028-8288-5b20-9ac1-538d904dbaba
-- title:
--   Mean square of short rough square sums on minor arcs, low block lengths
-- statement:
--   For every $A>0$ there is $B_0>0$ such that for all $B\ge B_0$, $0<\varepsilon\le5/6$ and $\eta>0$ there are $C>0$ and $X_0\ge2$ such that, writing $Y=X^{7/12+\varepsilon/2}$ and $P=(\log X)^B$, for all $X\ge X_0$ and $H$ with $Y^{2/3+\eta}P^{-4}\le H<X^{7/18+\varepsilon}P^{-4}$ and $H\le YP^{-4}$, and every real $\alpha$ outside the major arcs of level $P$ for $H$, the sum of the integrals of $|S(t,\alpha)|^2$ over $t\in[Y/4-H,Y/4]$ and over $t\in[Y/4,Y]$ is at most $CH^2/(\log X)^{A+2}$, where $S(t,\alpha)$ is the sum of $e(\alpha m^2)$ over $Y^{1/4}P^{-2}$ rough $m$ with $\sqrt Y/2\le m<\sqrt Y$ and $t<m^2\le t+H$.
-- source:
--   A. V. Kumchev and J. Y. Liu, Sums of primes and squares of primes in short intervals, 2007, arXiv:0801.0130, page 15, display 52, Lemma 3.4

import Mathlib
import Definitions.hex_91.hex_42.Def_LL_SPLIT_block_low_theta_arcs_rough_windowY
import Definitions.hex_ea.hex_2a.Def_LL_SPLIT_block_low_theta_arcs_rough_majorArcs
import Definitions.hex_68.hex_f2.Def_LL_SPLIT_block_low_theta_arcs_rough_squareWindow
import Definitions.hex_cc.hex_9c.Def_LL_SPLIT_block_low_theta_arcs_rough_roughWeight
import Definitions.hex_23.hex_4c.Def_LL_SPLIT_block_low_theta_arcs_rough_roughShortSum

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

namespace LL_SPLIT_block_low_theta_arcs_rough
theorem leaf_rough_block_energy_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          ((∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) +
            ∫ t in (windowY X ε / 4)..windowY X ε,
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ (A + 2) := by sorry
end LL_SPLIT_block_low_theta_arcs_rough
