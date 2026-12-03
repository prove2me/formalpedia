-- Prove2me | Theorems.hex_57.hex_8e.Thm_Kyprianou_Ch05_karamataMonoDensityAbelian
-- name    : Kyprianou.Ch05.karamataMonoDensityAbelian
-- status  : Disproved
-- author  : @daga2
-- created : 2026-12-03T00:48:31.524902+00:00
-- url     : https://prove2.me/theorems/578eee7f-1a9a-58ad-8046-4d885e81e800
-- title:
--   Theorem 5.14, Abelian direction: density asymptotic implies cumulative asymptotic
-- statement:
--   Abelian direction of Theorem 5.14 (Kyprianou p. 127). If a nonnegative ultimately monotone density $u$ of $U$ satisfies $u(x) \sim x^{\rho-1} L(x)/\Gamma(\rho)$ as $x \to \infty$, with $\rho > 0$ and $L$ slowly varying, then the cumulative mass $U([0,x]) \sim x^\rho L(x)/\Gamma(1+\rho)$. This is Karamata's theorem for integrals of regularly varying functions; monotonicity is not needed for this direction.
-- source:
--   Kyprianou (2006), Fluctuations of Lévy Processes with Applications, first edition, Theorem 5.14, printed p. 127.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Theorem 5.14, Abelian direction: a density asymptotic implies the
cumulative asymptotic (Karamata's theorem for integrals). -/
theorem karamataMonoDensityAbelian
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1)) →
    (Tendsto
       (fun x : Real =>
         (cumulativePotential U x).toReal /
           (x ^ rho * L x / Real.Gamma (1 + rho)))
       atTop (nhds 1)) := by
  sorry

end Kyprianou.Ch05
