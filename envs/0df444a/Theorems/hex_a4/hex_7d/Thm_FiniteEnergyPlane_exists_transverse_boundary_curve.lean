-- Prove2me | Theorems.hex_a4.hex_7d.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
-- name    : FiniteEnergyPlane.exists_transverse_boundary_curve
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:46:13.859116+00:00
-- url     : https://prove2.me/theorems/a47d01ef-e4fd-5716-a6b0-f949842f5db7
-- title:
--   The boundary curve of a nonconstant pseudoholomorphic disk with boundary on a spanning disk is C1 and positively transverse
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$.
--
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed the disk of radius $\rho>1$ into $S$ (an injective immersion), and let $K\subset\{|z|<\rho\}$ be compact. Let $u$ be smooth and nonvanishing on the closed unit disk $\bar D$, $\tilde J$-holomorphic and nonconstant on $D$, with $u(\partial D)\subset e(K)$.
--
--   Then there is a curve $C:\mathbb{R}\to K$ with $u(e^{2\pi i s})=e(C(s))$ for all $s$, and
--   1. $C$ is $C^1$ and $1$-periodic;
--   2. $\lambda_0\big(De(C(s))\,C'(s)\big)>0$ for all $s$;
--   3. $C$ is the only curve in $K$ with $u(e^{2\pi i s})=e(C(s))$.
--
--   Role: expresses the boundary of a nonconstant disk in the parameter plane of the spanning disk, as a $C^1$ loop transverse to the characteristic foliation.
--
--   **Formalization Note** The embedding hypothesis is `IsEmbeddedDisk H e ρ`, $\lambda_0$ is `liouville`, the circle is `ccwLoop 1`, and item 2 is `0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))`. Nonconstancy is the existence of two points of the open disk with different values.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Lemma 2.2 and § 2; H. Hofer, Invent. Math. 114 (1993), § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The boundary curve of a pseudoholomorphic disk with boundary on a disk in `S`. Let `e` embed a disk of
radius `ρ > 1` into `S` and `K ⊆ ball 0 ρ` be compact. Let `u` be smooth and nonvanishing on the closed unit
disk, `J̃`-holomorphic and nonconstant inside, with `u(∂D) ⊆ e(K)`. Then there is a unique curve `C` in `K`
with `u(e^{2πis}) = e(C s)`; it is `C¹`, `1`-periodic, and positively transverse to the characteristic
foliation: `λ₀(De(C s) C'(s)) > 0`. -/
theorem exists_transverse_boundary_curve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (u : ℂ → V 1)
    (hsm : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K)
    (hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    ∃ C : ℝ → ℂ, ContDiff ℝ 1 C ∧ Function.Periodic C 1 ∧ (∀ s, C s ∈ K) ∧
      (∀ s, u (ccwLoop 1 s) = e (C s)) ∧
      (∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) ∧
      ∀ c : ℝ → ℂ, (∀ s, c s ∈ K ∧ u (ccwLoop 1 s) = e (c s)) → c = C := by
  sorry

end FiniteEnergyPlane
