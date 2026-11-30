-- Prove2me | Theorems.hex_aa.hex_f2.Thm_NullConeJT_ads_cap_normalized_dilaton_flux
-- name    : NullConeJT.ads_cap_normalized_dilaton_flux
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:44:51.866842+00:00
-- url     : https://prove2.me/theorems/aaf22095-cba3-5e01-b89b-735556386fdc
-- title:
--   JT gravity §2.1 — Null dilaton equation and integral on the normalized cap ray
-- statement:
--   For the explicit AdS$_2$ diamond of width $w>0$ and cap fraction $0<\epsilon<1$, use the affine parameter reset and normalized at the cap in Eq. (2.4). Assume the regular stationary JT chart data and that the ray lies in the closure of the stationary patch. The dilaton pulled back to that ray satisfies $\Phi''=-(\varphi')^2$, and its corner shift from the matching affine vacuum profile is $-\int_0^{u_*}(u_*-u)(\varphi'(u))^2\,\mathrm du$.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.5) in the cap-normalized affine parameter of Eq. (2.4). https://arxiv.org/html/2611.34924v1#S2.E5

import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set NullConeJT
open scoped ContDiff

theorem NullConeJT.ads_cap_normalized_dilaton_flux (D : Set Point) (L ε w : ℝ) (spin : OneForm)
    (m : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ)
    (stationary : JTAdsNullStationary D L spin m φ boundary)
    (capPos : 0 < ε) (capInterior : ε < 1) (widthPos : 0 < w) :
    let angle := fun x : ℝ => Real.arctan (Real.sinh (x / (2 * L)))
    let σS := angle w
    let σc := angle (ε * w)
    let uc := tipAffine L σc
    let scale := deriv (distanceInAffine L (σc - σS)) uc
    let U := capClock L σc σS
    let ray := fun t =>
      let s := sigmaOfAffine L (uc + t / scale)
      (s - σS, s)
    (∀ t ∈ Icc 0 U, ray t ∈ closure D) →
    0 < U ∧ ray 0 = (σc - σS, σc) ∧ ray U = (0, σS) ∧
    (∀ t ∈ Ioo 0 U,
      HasDerivAt (deriv (m 2 ∘ ray)) (-((deriv (φ ∘ ray) t) ^ 2)) t) ∧
    (m 2 (ray U) - (m 2 (ray 0) + U * deriv (m 2 ∘ ray) 0) =
      -(∫ t in 0..U, (U - t) * (deriv (φ ∘ ray) t) ^ 2)) ∧
    m 2 (ray U) ≤ m 2 (ray 0) + U * deriv (m 2 ∘ ray) 0 := by sorry
