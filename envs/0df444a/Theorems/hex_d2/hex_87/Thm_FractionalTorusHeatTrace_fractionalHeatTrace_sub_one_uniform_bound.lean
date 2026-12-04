-- Prove2me | Theorems.hex_d2.hex_87.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_sub_one_uniform_bound
-- name    : FractionalTorusHeatTrace.fractionalHeatTrace_sub_one_uniform_bound
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T14:53:55.170073+00:00
-- url     : https://prove2.me/theorems/d28762a5-a957-5b6b-982e-87fa3a133b05
-- title:
--   Excited-mode expansion and uniform Weyl envelope for $Z_{\Lambda,\alpha}(s) - 1$ ($0 < \alpha \le 2$)
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with dual lattice $\Lambda^*$, and let $0 < \alpha \le 2$. Then:
--
--   1. For every $s > 0$, the fractional heat-trace series $\sum_{k \in \Lambda^*} \exp(-s (2\pi \|k\|)^\alpha)$ is unconditionally summable.
--   2. For every $s > 0$, subtracting the $k = 0$ mode gives the excited-mode expansion
--
--   $$
--   \mathcal{Z}_{\Lambda,\alpha}(s) - 1 = \sum_{k \in \Lambda^* \setminus \{0\}} \exp\!\left(-s (2\pi \|k\|)^\alpha\right).
--   $$
--
--   3. There exist constants $A, B > 0$ (depending only on $d, \Lambda, \alpha$) such that for all $s > 0$,
--
--   $$
--   \mathcal{Z}_{\Lambda,\alpha}(s) - 1 \le A + B\,s^{-d/\alpha}.
--   $$
-- source:
--   Supporting lemma (9C) for FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem fractionalHeatTrace_sub_one_uniform_bound
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (∀ s : ℝ, 0 < s →
      Summable (fun k : dualLattice Λ =>
        Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α))) ∧
    (∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 =
        ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          Real.exp (-s * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)) ∧
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s : ℝ, 0 < s →
      fractionalHeatTrace Λ α s - 1 ≤ A + B * s ^ (-((d : ℝ) / α))) := by sorry

end FractionalTorusHeatTrace
