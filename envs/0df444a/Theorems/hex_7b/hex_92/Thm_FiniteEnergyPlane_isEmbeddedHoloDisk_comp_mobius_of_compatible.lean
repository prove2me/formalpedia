-- Prove2me | Theorems.hex_7b.hex_92.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_comp_mobius_of_compatible
-- name    : FiniteEnergyPlane.isEmbeddedHoloDisk_comp_mobius_of_compatible
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:16:02.717351+00:00
-- url     : https://prove2.me/theorems/7b921a56-c83f-574c-b026-e30a63e5ed56
-- title:
--   Reparametrizing an embedded holomorphic disk by an automorphism of the disk (compatible J)
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on $\mathbb{R}^4\setminus\{0\}$. Let $e:\mathbb{C}\to\mathbb{R}^4$, $z_0\in\mathbb{C}$ and $A\subset\mathbb{C}$, and let $w$ be an embedded $\tilde J$-holomorphic disk without punctures whose boundary loop is $t\mapsto e(c(t))$ with $c$ in $A$ and $c-z_0$ of winding number $1$. Let $a\in\mathbb{C}$ with $|a|<1$, $\alpha\in\mathbb{R}$, and
--   $$\varphi(z)=e^{i\alpha}\,\frac{z-a}{1-\bar a z}.$$
--   Then $w\circ\varphi$ is again an embedded $\tilde J$-holomorphic disk without punctures whose boundary loop lies in $e(A)$ and winds once around $e(z_0)$, and $(w\circ\varphi)(\bar D)=w(\bar D)$ for the closed unit disk $\bar D$.
--
--   Role: the reparametrization invariance of embedded holomorphic disks with boundary on a disk in $S$, used in `FiniteEnergyPlane.exists_imageCoordinate_of_isEmbeddedHoloDisk`.
--
--   **Formalization Note** Membership is `IsEmbeddedHoloDisk H J e z₀ A` of `FiniteEnergyPlane_SpanningDisk`; the hypotheses on $H$ and $J$ are `IsStrictlyStarShapedLevel H` and `IsCompatibleXiStructure H J`, and none are made on $e$. $\bar a$ is `(starRingEnd ℂ) a` and $\varphi$ is written out in the statement.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrizing an embedded `J̃`-holomorphic disk by a holomorphic automorphism of the unit disk.
Let `S = H⁻¹(1)` be strictly star-shaped and `J` a compatible complex structure on `ξ`. Let `w` be an embedded `J̃`-holomorphic disk whose boundary loop lies in `e(A)` and winds once around
`e z₀`, and let `φ(z) = e^{iα} (z - a) / (1 - ā z)` with `|a| < 1` and `α` real. Then `w ∘ φ` is again
such a disk, and it has the same image of the closed unit disk. -/
theorem isEmbeddedHoloDisk_comp_mobius_of_compatible (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1)
    (z₀ : ℂ) (A : Set ℂ) (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) (a : ℂ)
    (ha : ‖a‖ < 1) (α : ℝ) :
    IsEmbeddedHoloDisk H J e z₀ A
        (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ∧
      (fun z => w (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) ''
          closedBall 0 1 = w '' closedBall 0 1 := by
  sorry

end FiniteEnergyPlane
