-- Prove2me | Theorems.hex_c5.hex_0a.Thm_NullConeGravity_areal_chart_optical_transport
-- name    : NullConeGravity.areal_chart_optical_transport
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:53:06.167534+00:00
-- url     : https://prove2.me/theorems/c50a0197-8b4f-482f-bb55-568694baf38f
-- title:
--   Null cone §3.2 — Areal-chart optical transport on each generator
-- statement:
--   Given a regular expanding ray with positive affine area-radius slope, assume the areal-coordinate relation $\rho(u(v))=Rv$, the vacuum affine focusing equation, and the change of the squared shear under the affine-to-areal reparametrization. Then $u$ has derivative $R/p$, the logarithmic slope satisfies Eq. (3.26a) with $Q(v)=v S_v(v)/8$, and the integrated slope and clock identities hold at every intermediate cut. The theorem permits arbitrary dependence on the generator label. Its inputs specify the optical equations and the regular chart; the transverse vacuum equations are a separate construction.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (3.25f), (3.26a–d), (3.27). https://arxiv.org/html/2611.34924v1#S3.E26.1

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter MeasureTheory Set
open scoped Interval Topology

theorem NullConeGravity.areal_chart_optical_transport {Y : Type*} (ε : ℝ) (R : Y → ℝ) (hR : ∀ y, 0 < R y)
    (ρ p u affineShear areaShear : Y → ℝ → ℝ)
    (expanding : ∀ y v, v ∈ Icc ε 1 → 0 < p y (u y v))
    (areaChart : ∀ y v, v ∈ Icc ε 1 → ∀ᶠ w in 𝓝 v, ρ y (u y w) = R y * w)
    (chartDifferentiable : ∀ y v, v ∈ Icc ε 1 → DifferentiableAt ℝ (u y) v)
    (slope : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (ρ y) (p y (u y v)) (u y v))
    (raychaudhuri : ∀ y v, v ∈ Icc ε 1 → HasDerivAt (p y)
      (-(ρ y (u y v) / 8) * affineShear y (u y v)) (u y v))
    (shearTransform : ∀ y v, v ∈ Icc ε 1 →
      affineShear y (u y v) = (p y (u y v) / R y) ^ 2 * areaShear y v)
    (shearContinuous : ∀ y, ContinuousOn (areaShear y) (Icc ε 1))
    (shearNonnegative : ∀ y v, v ∈ Icc ε 1 → 0 ≤ areaShear y v)
    (capNonnegative : 0 ≤ ε) :
    let Q := fun y v => v * areaShear y v / 8
    let Xi := fun y v => ∫ w in ε..v, Q y w
    ∀ y v, v ∈ Icc ε 1 →
      HasDerivAt (fun w => Real.log (p y (u y w))) (-Q y v) v ∧
      HasDerivAt (u y) (R y / p y (u y v)) v ∧
      p y (u y v) = p y (u y ε) * Real.exp (-Xi y v) ∧
      p y (u y ε) * (u y v - u y ε) = R y * (∫ w in ε..v, Real.exp (Xi y w)) := by sorry
