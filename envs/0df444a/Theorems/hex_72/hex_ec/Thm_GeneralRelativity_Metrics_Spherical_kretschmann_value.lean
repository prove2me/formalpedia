-- Prove2me | Theorems.hex_72.hex_ec.Thm_GeneralRelativity_Metrics_Spherical_kretschmann_value
-- name    : GeneralRelativity.Metrics.Spherical.kretschmann_value
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-10T18:05:54.496633+00:00
-- url     : https://prove2.me/theorems/72ec5c2d-55e4-5690-af6d-b404eefc4dc4
-- title:
--   The Kretschmann scalar of the static spherical chart
-- statement:
--   On the regular chart of the static spherically symmetric metric $ds^2 = -f(r)\,dt^2 + f(r)^{-1}dr^2 + r^2 d\theta^2 + r^2\sin^2\theta\,d\varphi^2$, the Kretschmann scalar $K = R_{\rho\sigma\mu\nu}R^{\rho\sigma\mu\nu}$ equals $$K = f''(r)^2 + \frac{4\,f'(r)^2}{r^2} + \frac{4\,(1 - f(r))^2}{r^4}$$ in terms of the profile and its first two derivatives at the radius.
-- source:
--   Physlib `spherical-metric-final`, Relativity/General/Metrics/Spherical/Kretschmann.lean (commit 2753016b); Wald, General Relativity (1984), Sec. 3.2; Misner-Thorne-Wheeler, Gravitation (1973), Sec. 13.5

import Mathlib
import Definitions.hex_5c.hex_4b.Def_PhyslibSphericalKretschmann

namespace GeneralRelativity

namespace Metrics.Spherical

theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  sorry

end Metrics.Spherical

end GeneralRelativity
