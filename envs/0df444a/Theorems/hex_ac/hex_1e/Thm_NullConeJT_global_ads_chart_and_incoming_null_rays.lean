-- Prove2me | Theorems.hex_ac.hex_1e.Thm_NullConeJT_global_ads_chart_and_incoming_null_rays
-- name    : NullConeJT.global_ads_chart_and_incoming_null_rays
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:56:53.102284+00:00
-- url     : https://prove2.me/theorems/ac1e6d0e-ed79-58f7-bc26-f3139b7c0e50
-- title:
--   JT gravity §2.1 — The AdS₂ metric and its incoming null rays
-- statement:
--   In the specified AdS$_2$ strip with radius $L>0$, the coframes $L\sec\sigma\,\mathrm d\tau$, $L\sec\sigma\,\mathrm d\sigma$ and connection $\tan\sigma\,\mathrm d\tau$ solve the JT torsion and curvature constraints and give the metric coefficient in Eq. (2.3). For $0<\sigma_S<\pi/2$, the two incoming rays with $\tau=|\sigma|-\sigma_S$ have null tangents, lie in the strip, meet at $(-\sigma_S,0)$, and end at the distinct corners $(0,\pm\sigma_S)$. This is a direct construction in the given chart. Identifying an arbitrary physical diamond with this centered chart requires a separate geometric argument.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.3). https://arxiv.org/html/2611.34924v1#S2.E3

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open NullConeJT Set

theorem NullConeJT.global_ads_chart_and_incoming_null_rays (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS) (cornerDomain : σS < Real.pi / 2) :
    let timeCoframe : OneForm := fun p => (L / Real.cos p.2, 0)
    let spaceCoframe : OneForm := fun p => (0, L / Real.cos p.2)
    let spin : OneForm := fun p => (Real.tan p.2, 0)
    let right : ℝ → Point := fun s => (s - σS, s)
    let left : ℝ → Point := fun s => (s - σS, -s)
    (∀ p : Point, |p.2| < Real.pi / 2 →
        (∀ i, constraints timeCoframe spaceCoframe spin L p i = 0) ∧
        (∀ v : ℝ × ℝ, metric timeCoframe spaceCoframe p v v =
          L^2 / Real.cos p.2 ^ 2 * (-(v.1^2) + v.2^2)) ∧
        scalarCurvature timeCoframe spaceCoframe spin p = -2 / L^2) ∧
    (∀ s ∈ Icc 0 σS,
      |(right s).2| < Real.pi / 2 ∧ |(left s).2| < Real.pi / 2 ∧
      (right s).1 = |(right s).2| - σS ∧ (left s).1 = |(left s).2| - σS ∧
      metric timeCoframe spaceCoframe (right s) (1, 1) (1, 1) = 0 ∧
      metric timeCoframe spaceCoframe (left s) (1, -1) (1, -1) = 0) ∧
    right 0 = (-σS, 0) ∧ left 0 = (-σS, 0) ∧ right σS = (0, σS) ∧ left σS = (0, -σS) ∧ left σS ≠ right σS := by sorry
