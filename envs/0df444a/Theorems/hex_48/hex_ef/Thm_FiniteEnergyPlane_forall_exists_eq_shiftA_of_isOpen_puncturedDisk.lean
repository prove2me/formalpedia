-- Prove2me | Theorems.hex_48.hex_ef.Thm_FiniteEnergyPlane_forall_exists_eq_shiftA_of_isOpen_puncturedDisk
-- name    : FiniteEnergyPlane.forall_exists_eq_shiftA_of_isOpen_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:35:39.993821+00:00
-- url     : https://prove2.me/theorems/48efc5c9-e8fc-5b69-9171-2a8c9001cf71
-- title:
--   A downward translate of an open piece of an embedded punctured disk inside the disk spreads to the whole disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$, let $J$ be a $d\lambda$-compatible complex structure on $\xi$ and $\tilde J$ its $\mathbb{R}$-invariant extension to $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$, and write $\tau\cdot y=e^{2\tau}y$ for the $\mathbb{R}$-action (translation by $\tau$ in the symplectization coordinate). Let $e$ embed the disk $B_\rho$ ($\rho>1$) into $S$.
--
--   Let $\Gamma$ be a finite subset of the open unit disk $D$ and let $u:\overline D\setminus\Gamma\to\mathbb{R}^4\setminus\{0\}$ be a finite-energy $\tilde J$-holomorphic punctured disk whose boundary loop lies in $e(B_\rho)$ and winds once around $e(z_0)$. Assume that $u$ is an embedding of $\overline D\setminus\Gamma$ and that every puncture is negative and asymptotic to a nondegenerate periodic Reeb orbit. Let $\tau<0$ and let $W\subset D\setminus\Gamma$ be a nonempty open set such that
--   $$\tau\cdot u(z)\in u(D\setminus\Gamma)\qquad\text{for every }z\in W .$$
--   Then $\tau\cdot u(z)\in u(D\setminus\Gamma)$ for every $z\in D\setminus\Gamma$.
--
--   Role: a global rigidity statement for embedded punctured disks with boundary on a disk in $S$: an open piece of the surface translated downward inside the surface forces the whole surface translated downward to lie in it.
--
--   **Formalization Note** The hypotheses on $u$ are `IsDiskCurve H J e z₀ (ball 0 ρ) Γ u`, `IsEmbeddedOnDisk Γ u` and, for each `z ∈ Γ`, some `ReebOrbit H` $Q$ with `Q.IsNondegenerate` and `IsNondegenerateEnd H u (cylEndAt z) Q (-1)`, together with `IsStrictlyStarShapedLevel H`, `IsCompatibleXiStructure H J`, `IsEmbeddedDisk H e ρ`. The translate is `shiftA τ u z = Real.exp (2 * τ) • u z`; membership in the image is `∃ ζ ∈ ball 0 1 \ Γ, u ζ = shiftA τ u z`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14 and Section 10

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Partners of an open piece of an embedded punctured disk under a downward translation
spread to the whole punctured disk. -/
theorem forall_exists_eq_shiftA_of_isOpen_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0) (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty)
    (hWD : W ⊆ ball 0 1 \ (Γ : Set ℂ))
    (hpart : ∀ z ∈ W, ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z) :
    ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), u ζ = shiftA τ u z := by
  sorry

end FiniteEnergyPlane
