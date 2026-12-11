-- Prove2me | Theorems.hex_9f.hex_c9.Thm_LL_SPLIT_block_low_theta_arcs_leaf_major_arc_block_low_theta
-- name    : LL_SPLIT_block_low_theta_arcs.leaf_major_arc_block_low_theta
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-11T15:07:53.840867+00:00
-- url     : https://prove2.me/theorems/9fc90380-daa6-5c08-ba70-5d001d195dc1
-- title:
--   Pointwise major arc approximation for $p+m^2$ with rough $m$, low block lengths
-- statement:
--   For every $A>0$ there is $B_0>0$ such that for all $B\ge B_0$, $0<\varepsilon\le5/6$ and $\eta>0$ there are $C>0$ and $X_0\ge2$ such that, with $Y=X^{7/12+\varepsilon/2}$ and $P=(\log X)^B$, for all $X\ge X_0$ and $H$ with $Y^{2/3+\eta}P^{-4}\le H<X^{7/18+\varepsilon}P^{-4}$ and $H\le YP^{-4}$, and every natural $n$, the squared modulus of the major arc error at $n$ is at most $CY/(\log X)^A$.
-- source:
--   A. V. Kumchev and J. Y. Liu, Sums of primes and squares of primes in short intervals, 2007, arXiv:0801.0130, page 7, display 28

import Mathlib
import Definitions.hex_e2.hex_65.Def_LL_SPLIT_block_low_theta_arcs_ee
import Definitions.hex_91.hex_37.Def_LL_SPLIT_block_low_theta_arcs_gaussS
import Definitions.hex_cb.hex_d2.Def_LL_SPLIT_block_low_theta_arcs_A2
import Definitions.hex_d0.hex_33.Def_LL_SPLIT_block_low_theta_arcs_windowY
import Definitions.hex_71.hex_ca.Def_LL_SPLIT_block_low_theta_arcs_windowPairs
import Definitions.hex_6e.hex_b4.Def_LL_SPLIT_block_low_theta_arcs_series2
import Definitions.hex_40.hex_0a.Def_LL_SPLIT_block_low_theta_arcs_roughCount
import Definitions.hex_19.hex_c4.Def_LL_SPLIT_block_low_theta_arcs_f2Weight
import Definitions.hex_66.hex_cb.Def_LL_SPLIT_block_low_theta_arcs_singInt
import Definitions.hex_10.hex_ee.Def_LL_SPLIT_block_low_theta_arcs_roughPairs
import Definitions.hex_6c.hex_08.Def_LL_SPLIT_block_low_theta_arcs_representationPolynomial
import Definitions.hex_b8.hex_31.Def_LL_SPLIT_block_low_theta_arcs_majorArcs
import Definitions.hex_9c.hex_8d.Def_LL_SPLIT_block_low_theta_arcs_minorCoefficient
import Definitions.hex_8a.hex_ab.Def_LL_SPLIT_block_low_theta_arcs_majorError

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

namespace LL_SPLIT_block_low_theta_arcs
theorem leaf_major_arc_block_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ n : ℕ, ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
            C * windowY X ε / Real.log X ^ A := by sorry
end LL_SPLIT_block_low_theta_arcs
