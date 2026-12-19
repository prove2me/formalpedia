-- Prove2me | Theorems.hex_9a.hex_65.Thm_FiniteEnergyPlane_exists_isGraphChart_lift_of_hasExpAsymptoticsEnd
-- name    : FiniteEnergyPlane.exists_isGraphChart_lift_of_hasExpAsymptoticsEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:59:17.26483+00:00
-- url     : https://prove2.me/theorems/9a65a878-d42b-58a5-b315-6aa8fffcfd1b
-- title:
--   Graph chart around an embedded punctured holomorphic disk with exponentially convergent ends, with a continuous lift of the boundary fibres
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J$ a $d\lambda_0$-compatible complex structure on $\xi$ and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}^4\setminus\{0\}\cong\mathbb{R}\times S$, with coordinates $(a,w)$. Let $e$ embed the disk of radius $\rho>1$ into $S$ so that, on $B_\rho$, its characteristic field vanishes only at $z_0$, which is positive and nicely elliptic.
--
--   Let $\Gamma_0$ be a nonempty finite subset of the open unit disk $D$ and $u_0$ a map that is smooth and nonvanishing on $\overline D\setminus\Gamma_0$, $\tilde J$-holomorphic with finite Hofer energy on $D\setminus\Gamma_0$, whose boundary loop is $u_0(e^{2\pi it})=e(c(t))$ for a loop $c$ in $B_\rho$ winding once around $z_0$, and which is an embedding of $\overline D\setminus\Gamma_0$ (injective, with injective derivative up to the boundary). Assume that at every puncture $w\in\Gamma_0$, in the cylindrical coordinates $(s,t)\mapsto w+e^{-2\pi s}e^{-2\pi it}$, the map $u_0$ converges to the trivial cylinder over some periodic Reeb orbit $Q=(x,T)$ with sign $-1$ exponentially fast in $C^\infty$: for some $b>0$ and $d,c$, both $a+Ts-d$ and $w-x(-Tt+c)$ decay like $e^{-bs}$ together with all their derivatives.
--
--   Then there is a graph chart of some width $c>0$ around $(\Gamma_0,u_0)$, in the sense of the definition `FiniteEnergyPlane_GraphChart`: a map $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and $R>1$ such that $\Phi$ is smooth, nonvanishing and has bijective derivative on $(B_R\setminus\Gamma_0)\times B_c$; $\Phi(z,0)=u_0(z)$ on $\overline D\setminus\Gamma_0$; $\Phi(e^{2\pi it},b)\in e(B_\rho)$ for real $b$ with $|b|<c$; and at each puncture, in the cylindrical coordinates above and the coordinates $(a,w)$, $\Phi$ converges in $C^\infty$, uniformly in $t$ and in $b\in B_c$, to a map $(s,t,b)\mapsto(-Ts,0)+\Psi_0(t,b)$ with $\Psi_0$ smooth and $1$-periodic in $t$ and with injective derivative for $|b|\le c$. Moreover the fibres over the boundary circle lift continuously to the parameter disk: there is a continuous $g:\mathbb R\times\mathbb R\to\mathbb C$ with $g(t,b)\in B_\rho$ and $\Phi(e^{2\pi it},b)=e(g(t,b))$ for all $t$ and all real $b$ with $|b|<c$.
--
--   Role: one ingredient of the local Fredholm description of the punctured disks of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999); used for `FiniteEnergyPlane.exists_isGraphChart_lift_puncturedDisk`.
--
--   **Formalization Note** The hypotheses are `IsStrictlyStarShapedLevel H`, `IsEmbeddedDisk H e ρ`, `HasNicelyEllipticPoint e z₀ ρ`, `IsCompatibleXiStructure H J`, `Γ₀.Nonempty`, `IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀`, `IsEmbeddedOnDisk Γ₀ u₀`, and, for every `w ∈ Γ₀`, some `Q : ReebOrbit H` and `b > 0` with `HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b`. The chart condition is `IsGraphChart H e ρ Γ₀ u₀ c Φ`; in `IsGraphChart` the coordinates $(a,w)$ are `symplCoord H`. The lift is `∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball 0 ρ ∧ Φ (ccwLoop 1 t, b) = e (g (t, b))`. It does not follow from `IsGraphChart`, because `e` is assumed injective only on the open disk `ball 0 ρ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, Section 11 (local model: chart on the punctured disk times a ball, graphs with real boundary values)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A graph chart around an embedded punctured disk with exponentially convergent ends. Let
`S = H⁻¹(1) ⊂ V 1` be strictly star-shaped, `e` an embedded disk in `S` of radius `ρ` with nicely
elliptic point `z₀`, `J` a compatible complex structure on `ξ`, and `(Γ₀, u₀)` a punctured
`J̃`-holomorphic disk with boundary on `e(B_ρ)` (`IsDiskCurve`), at least one puncture, embedded on the
closed disk minus `Γ₀`. Assume that at every puncture `w ∈ Γ₀` the end of `u₀` in the cylindrical
coordinates `cylEndAt w` converges to the trivial cylinder over some periodic Reeb orbit with sign
`-1`, exponentially fast in `C^∞` (`HasExpAsymptoticsEnd`). Then there is a graph chart `Φ` of
some width `c` around `(Γ₀, u₀)` (`IsGraphChart H e ρ Γ₀ u₀ c Φ`). Moreover the fibres over real `b` on the unit circle
lift continuously to the parameter disk: `Φ (e^{2πit}, b) = e (g (t, b))` for `|b| < c`, with `g` continuous
and values in `B_ρ`. -/
theorem exists_isGraphChart_lift_of_hasExpAsymptoticsEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (c : ℝ) (Φ : ℂ × ℂ → V 1), IsGraphChart H e ρ Γ₀ u₀ c Φ ∧
      ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)) := by
  sorry

end FiniteEnergyPlane
