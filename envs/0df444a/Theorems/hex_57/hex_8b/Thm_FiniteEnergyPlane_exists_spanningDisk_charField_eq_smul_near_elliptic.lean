-- Prove2me | Theorems.hex_57.hex_8b.Thm_FiniteEnergyPlane_exists_spanningDisk_charField_eq_smul_near_elliptic
-- name    : FiniteEnergyPlane.exists_spanningDisk_charField_eq_smul_near_elliptic
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T20:55:06.538976+00:00
-- url     : https://prove2.me/theorems/578b616d-18f2-518a-bd13-64a09e4d2853
-- title:
--   Normal form of a special spanning disk at its nicely elliptic point: a radial characteristic foliation
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$ and Reeb orbit $P=(x,T)$. Let $e$ be a special spanning disk for $P$ with singular point $e(z_0)$, whose positive area satisfies $\int_{\mathring D}\max(\omega_0(\partial_se,\partial_te),0)<C$, and let $U$ be a neighbourhood of $z_0$. For a disk $f$ write $V_f$ for its characteristic field on the parameter plane, $(ds\wedge dt)(V_f,\cdot)=f^*\lambda$. Then there are
--
--   1. a special spanning disk $e'$ for $P$ with singular point $e'(z_0)=e(z_0)$, equal to $e$ off $U$, of positive area less than $C$;
--   2. a radius $r>0$, a constant $c>0$, and a smooth map $\varphi:\mathbb{C}\to\mathbb{C}$ with $\varphi(0)=z_0$, injective on the disk $|\zeta|<r$ with positive Jacobian there and mapping it into the open unit disk $\mathring D$, such that
--   $$V_{e'\circ\varphi}(\zeta)=c\,\zeta\qquad(|\zeta|<r).$$
--
--   So near its singular point the spanning disk can be changed, inside any prescribed neighbourhood and without changing its global properties, to one whose characteristic foliation is exactly radial in a suitable orientation-preserving chart. This is the normal form used to construct embedded holomorphic disks near the singular point.
--
--   **Formalization Note** The terms special spanning disk and characteristic field are `IsSpecialSpanningDisk` and `charField` of `FiniteEnergyPlane_SpanningDisk`; the positive area is `diskArea`, and the Jacobian is `LinearMap.det` of `fderiv ℝ φ ζ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Normal form of a special spanning disk at its singular point (Hofer (1993), § 4; Hryniewicz
(2014), § 3.2). Let `e` be a special spanning disk for `P` with singular point `e z₀` and positive area
less than `C`, and let `U` be a neighbourhood of `z₀`. There is a special spanning disk `e'` with the same
singular point, equal to `e` off `U` and of positive area less than `C`, together with an
orientation-preserving smooth chart `φ` of a ball `ball 0 r` into the open unit disk with `φ 0 = z₀`, in
which the characteristic field of `e'` is the radial field `ζ ↦ c ζ` for some `c > 0`. -/
theorem exists_spanningDisk_charField_eq_smul_near_elliptic (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (C : ℝ) (hC : diskArea e < ENNReal.ofReal C) (U : Set ℂ)
    (hU : U ∈ 𝓝 z₀) :
    ∃ e' : ℂ → V 1, IsSpecialSpanningDisk H P e' z₀ ∧ e' z₀ = e z₀ ∧ (∀ z ∉ U, e' z = e z) ∧
      diskArea e' < ENNReal.ofReal C ∧
      ∃ (φ : ℂ → ℂ) (c r : ℝ), 0 < c ∧ 0 < r ∧ ContDiff ℝ ∞ φ ∧ φ 0 = z₀ ∧
        Set.InjOn φ (ball 0 r) ∧ Set.MapsTo φ (ball 0 r) (ball 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) r, 0 < LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ)) ∧
        ∀ ζ ∈ ball (0 : ℂ) r, charField (fun ζ => e' (φ ζ)) ζ = (c : ℂ) * ζ := by
  sorry

end FiniteEnergyPlane
