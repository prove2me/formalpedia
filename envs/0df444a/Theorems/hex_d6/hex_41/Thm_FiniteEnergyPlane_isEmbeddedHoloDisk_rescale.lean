-- Prove2me | Theorems.hex_d6.hex_41.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_rescale
-- name    : FiniteEnergyPlane.isEmbeddedHoloDisk_rescale
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:47:06.622685+00:00
-- url     : https://prove2.me/theorems/d6419bd4-30bd-590a-a92d-f40265732877
-- title:
--   Rescaling the parameter disk of a spanning disk with a nicely elliptic point and a holomorphic disk on it
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a complex structure on the contact planes and $\tilde J$ the induced almost complex structure on $\mathbb{R}^4\setminus\{0\}$. Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed the disk $B_\rho$ of radius $\rho>1$ into $S$, such that on $B_\rho$ the characteristic field of $e$ vanishes exactly at $z_0$, with $|z_0|<1$, and $z_0$ is positive and nicely elliptic. Let $u$ be an embedded $\tilde J$-holomorphic disk whose boundary loop is $u(e^{2\pi it})=e(c(t))$ with $|c(t)|<r$ and $t\mapsto c(t)-z_0$ of winding number $1$.
--
--   Let $s$ satisfy
--   $$1\le s,\qquad r\le s,\qquad s<\rho,$$
--   and put $e_s(z)=e(sz)$. Then
--   * $e_s$ embeds the disk $B_{\rho/s}$ (with $\rho/s>1$) into $S$;
--   * on $B_{\rho/s}$ the characteristic field of $e_s$ vanishes exactly at $z_0/s$, which lies in the open unit disk and is positive and nicely elliptic;
--   * $u$ is an embedded $\tilde J$-holomorphic disk for $e_s$ with boundary loop $u(e^{2\pi it})=e_s(c(t)/s)$, where $|c(t)/s|<1$ and $t\mapsto c(t)/s-z_0/s$ has winding number $1$.
--
--   Role: it moves the boundary of a holomorphic disk with boundary on $e(B_r)$, for any $r<\rho$, into the parameter unit disk, where the results on holomorphic disks with boundary on $e(D)$ apply.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $e_s$ is `fun z => e ((s : ℂ) * z)`. The hypotheses and conclusions are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` of `FiniteEnergyPlane_SpanningDisk`; the boundary set $A$ is `ball 0 r` before and `ball 0 1` after the rescaling.
-- source:
--   Elementary; setting of H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rescaling the parameter disk of a spanning disk. Let `e` embed the disk of radius `ρ` into `S` with
exactly one characteristic zero `z₀` there, positive and nicely elliptic, and let `u` be an embedded
`J̃`-holomorphic disk with boundary loop `t ↦ e (c t)`, `c` in the disk of radius `r`, winding once around
`z₀`. For `s` with `1 ≤ s`, `r ≤ s` and `s < ρ`, the rescaled map `z ↦ e (s z)` embeds the disk of radius
`ρ / s` with the single positive nicely elliptic point `z₀ / s`, and `u` is an embedded `J̃`-holomorphic
disk for it with boundary loop `t ↦ e (s · (c t / s))`, `c / s` in the open unit disk, winding once around
`z₀ / s`. -/
theorem isEmbeddedHoloDisk_rescale (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c : ℝ → ℂ)
    (hc : HasDiskBoundary e z₀ (ball 0 r) u c) (s : ℝ) (h1s : 1 ≤ s) (hrs : r ≤ s) (hsρ : s < ρ) :
    IsEmbeddedDisk H (fun z => e ((s : ℂ) * z)) (ρ / s) ∧
      HasNicelyEllipticPoint (fun z => e ((s : ℂ) * z)) (z₀ / s) (ρ / s) ∧
      IsEmbeddedHoloDisk H J (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u ∧
      HasDiskBoundary (fun z => e ((s : ℂ) * z)) (z₀ / s) (ball 0 1) u (fun t => c t / s) := by
  sorry

end FiniteEnergyPlane
