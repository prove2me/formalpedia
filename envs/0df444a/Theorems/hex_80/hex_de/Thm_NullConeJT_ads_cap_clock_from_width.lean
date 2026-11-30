-- Prove2me | Theorems.hex_80.hex_de.Thm_NullConeJT_ads_cap_clock_from_width
-- name    : NullConeJT.ads_cap_clock_from_width
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:20:33.693932+00:00
-- url     : https://prove2.me/theorems/80de59bd-d1f7-548a-a44c-fe29c7792f61
-- title:
--   JT gravity §2.1 — Cap-normalized clock as a function of width
-- statement:
--   For $L>0$ and $0<epsilon<1$, let the proper width be $w>0$. In the AdS$_2$ strip the right corner and cap have proper distances $w/2$ and $lambda_c=epsilon w/2$ from the center. Reset the affine clock to zero at the cap and fix the tangent by requiring $mathrm dlambda/mathrm du_*=1$ there. The corner reading is $L,(sinh(w/(2L))-sinh(lambda_c/L))/cosh(lambda_c/L)$. The reading is strictly increasing with width, and its extension to zero width has value zero.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.4c) and its width monotonicity. https://arxiv.org/html/2611.34924v1#S2.E4.3

import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh

open Set NullConeJT

theorem NullConeJT.ads_cap_clock_from_width (L ε : ℝ) (radius : 0 < L) (capPos : 0 < ε) (capInterior : ε < 1) :
    let angle := fun w : ℝ => Real.arctan (Real.sinh (w / (2 * L)))
    let reading := fun w => capClock L (angle (ε * w)) (angle w)
    (∀ w > 0,
      0 < angle (ε * w) ∧ angle (ε * w) < angle w ∧ angle w < Real.pi / 2 ∧
      diamondWidth L (angle w) = w ∧
      properDistance L (angle (ε * w) - angle w) (angle (ε * w)) = ε * w / 2) ∧
    (∀ w,
      reading w = L * (Real.sinh (w / (2 * L)) - Real.sinh ((ε * w / 2) / L)) /
        Real.cosh ((ε * w / 2) / L)) ∧
    (∀ w,
      let τ := angle (ε * w) - angle w
      let uc := tipAffine L (angle (ε * w))
      let scale := deriv (distanceInAffine L τ) uc
      0 < scale ∧ HasDerivAt (fun t => distanceInAffine L τ (uc + t / scale)) 1 0) ∧
    StrictMonoOn reading (Ici 0) ∧ reading 0 = 0 := by sorry
