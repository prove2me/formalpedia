-- Prove2me | Theorems.hex_81.hex_4a.Thm_FiniteEnergyPlane_expDecayCInfty_comp_cylEndAt_sub
-- name    : FiniteEnergyPlane.expDecayCInfty_comp_cylEndAt_sub
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:45:12.556759+00:00
-- url     : https://prove2.me/theorems/814adca1-b247-5d9d-9438-f68a65a5dc96
-- title:
--   A map smooth near a point converges exponentially in cylindrical coordinates at the point
-- statement:
--   Let $F$ be a real normed space, $w\in\mathbb C$, $r>0$ and $g:\mathbb C\to F$ smooth on the ball $B(w,r)$. Then $(s,t)\mapsto g(w+e^{-2\pi(s+it)})-g(w)$ decays like $e^{-2\pi s}$ in $C^\infty$. Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: asymptotics on a cylindrical end of data that extend smoothly over the puncture. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: $w+e^{-2\pi(s+it)}$ is `cylEndAt w s t`; the rate is $b=2\pi$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff Real

/-- Let `g` be smooth on a ball around `w`. In the cylindrical coordinates `z = w + e^{-2π(s+it)}` the
difference `g(z) - g(w)` decays like `e^{-2πs}` in `C^∞`. -/
theorem expDecayCInfty_comp_cylEndAt_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) (w : ℂ) (r : ℝ) (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball w r)) :
    ExpDecayCInfty (fun p : ℝ × ℝ => g (cylEndAt w p.1 p.2) - g w) (2 * π) := by
  sorry

end FiniteEnergyPlane
