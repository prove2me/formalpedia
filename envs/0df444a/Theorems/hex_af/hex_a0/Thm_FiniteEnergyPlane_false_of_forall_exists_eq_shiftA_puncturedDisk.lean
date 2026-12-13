-- Prove2me | Theorems.hex_af.hex_a0.Thm_FiniteEnergyPlane_false_of_forall_exists_eq_shiftA_puncturedDisk
-- name    : FiniteEnergyPlane.false_of_forall_exists_eq_shiftA_puncturedDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:46:14.667867+00:00
-- url     : https://prove2.me/theorems/afa00077-cdc2-5a91-9132-79e63fae2898
-- title:
--   An embedded punctured disk with positive dλ-energy has no downward translate inside itself
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$, let $J$ be a $d\lambda$-compatible complex structure on $\xi$ and $\tilde J$ its $\mathbb{R}$-invariant extension to $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$, and write $\tau\cdot y=e^{2\tau}y$ for the $\mathbb{R}$-action. Let $e$ embed the disk $B_\rho$ ($\rho>1$) into $S$.
--
--   Let $\Gamma$ be a finite subset of the open unit disk $D$ and let $u:\overline D\setminus\Gamma\to\mathbb{R}^4\setminus\{0\}$ be a finite-energy $\tilde J$-holomorphic punctured disk whose boundary loop lies in $e(B_\rho)$ and winds once around $e(z_0)$. Assume that $u$ is an embedding of $\overline D\setminus\Gamma$, that $\int_{D\setminus\Gamma}u^*d\lambda>0$, and that every puncture is negative and asymptotic to a nondegenerate periodic Reeb orbit. Then for no $\tau<0$ is
--   $$\tau\cdot u(D\setminus\Gamma)\subseteq u(D\setminus\Gamma).$$
--
--   Role: an embedded punctured disk with boundary on a disk in $S$ is not mapped into itself by a downward translation of the symplectization; together with a spreading statement this rules out open self-overlaps of the projection to $S$.
--
--   **Formalization Note** The hypotheses on $u$ are `IsDiskCurve H J e z₀ (ball 0 ρ) Γ u`, `IsEmbeddedOnDisk Γ u`, `0 < dlambdaEnergy H (ball 0 1 \ Γ) u` and, for each `z ∈ Γ`, some `ReebOrbit H` $Q$ with `Q.IsNondegenerate` and `IsNondegenerateEnd H u (cylEndAt z) Q (-1)`, with `IsStrictlyStarShapedLevel H`, `IsCompatibleXiStructure H J`, `IsEmbeddedDisk H e ρ`. The inclusion is `∀ z ∈ ball 0 1 \ Γ, ∃ ζ ∈ ball 0 1 \ Γ, u ζ = shiftA τ u z` with `shiftA τ u z = Real.exp (2 * τ) • u z`; the conclusion is `False`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14 and Section 10

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7f.hex_5e.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- An embedded punctured disk with positive `dλ`-energy is not translated downward into itself. -/
theorem false_of_forall_exists_eq_shiftA_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (Γ : Finset ℂ) (u : ℂ → V 1)
    (hu : IsDiskCurve H J e z₀ (ball 0 ρ) Γ u) (hemb : IsEmbeddedOnDisk Γ u)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ Γ) u)
    (hend : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.IsNondegenerate ∧
      IsNondegenerateEnd H u (cylEndAt z) Q (-1))
    (τ : ℝ) (hτ : τ < 0)
    (hall : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ ζ ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ),
      u ζ = shiftA τ u z) : False := by
  sorry

end FiniteEnergyPlane
