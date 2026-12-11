-- Prove2me | Theorems.hex_54.hex_e8.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_nonconstant
-- name    : FiniteEnergyPlane.aCoord_neg_and_boundary_pos_of_nonconstant
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T20:20:37.116167+00:00
-- url     : https://prove2.me/theorems/54e8098b-0051-5caf-be30-1b1fb6f8b8bd
-- title:
--   Nonconstant pseudoholomorphic disks with boundary on the level set have negative a and positively transverse boundary
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$, where $y=e^{2a}x$ with $x\in S$.
--
--   Let $u:\bar D\to\mathbb{R}^4\setminus\{0\}$ be smooth on the closed unit disk $\bar D$, $\tilde J$-holomorphic on the open disk $D$, nonconstant on $D$, with $u(\partial D)\subset S$. Write $u=(a,w)$. Then
--   1. $a<0$ on $D$;
--   2. the boundary loop $\ell(t)=u(e^{2\pi i t})$ satisfies $\lambda_0(\ell(t))\,\ell'(t)>0$ for every $t\in\mathbb{R}$.
--
--   Role: the boundary of a nonconstant disk with boundary on $S$ is positively transverse to $\xi$; no winding or embedding assumption on the boundary is needed.
--
--   **Formalization Note** $a$ is `aCoord H`, $\lambda_0$ is `liouville`, the boundary loop is `u ∘ ccwLoop 1`, and $\tilde J$-holomorphy is `JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u`. Smoothness is `ContDiffOn ℝ ∞ u (closedBall 0 1)`; nonconstancy is the existence of two points of the open disk with different values.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Lemma 2.2; H. Hofer, Invent. Math. 114 (1993), Lemma 19

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1995), Lemma 2.2, for disks with boundary on the level set. Let `u` be
smooth on the closed unit disk, avoiding `0`, `J̃`-holomorphic in the interior, nonconstant on the open
disk, and mapping the unit circle into `S = H⁻¹(1)`. Then `a = aCoord ∘ u` is negative in the open
disk, and the boundary loop `t ↦ u(e^{2πit})` is positively transverse to `ξ`: `λ₀(u)(∂ₜ u) > 0`. -/
theorem aCoord_neg_and_boundary_pos_of_nonconstant (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hsm0 : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol0 : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hSu : ∀ z ∈ sphere (0 : ℂ) 1, H (u z) = 1)
    (hncu : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂) :
    (∀ z ∈ ball (0 : ℂ) 1, aCoord H (u z) < 0) ∧
      ∀ t : ℝ, 0 < liouville (u (ccwLoop 1 t)) (deriv (fun s => u (ccwLoop 1 s)) t) := by
  sorry

end FiniteEnergyPlane
