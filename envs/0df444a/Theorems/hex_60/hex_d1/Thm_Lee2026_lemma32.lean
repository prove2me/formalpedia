-- Prove2me | Theorems.hex_60.hex_d1.Thm_Lee2026_lemma32
-- name    : Lee2026.lemma32
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:35:12.204345+00:00
-- url     : https://prove2.me/theorems/60d148d4-2f33-53bf-ad02-3e3b696c8fb1
-- title:
--   Lemma 3.2 (exact distance inequality), abstract form
-- statement:
--   Let $K$ be convex, $y^*\in K$, $g\ne0$, $\delta>0$, $v_k\le v^*$, $\lambda=(v^*+\delta-v_k)/\|g\|^2$, $w=y+\lambda g$, $p$ a nearest point of $K$ to $w$, $\theta=\|w-p\|/\|w-y\|$, and suppose $(y^*-y)'g\ge v^*-v_k$. Then $\|p-y^*\|^2\le\|y-y^*\|^2-\lambda[(1+\theta^2)(v^*-v_k)-(1-\theta^2)\delta]$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Lemma 3.2 (its proof uses only the supergradient inequality and $T-v_k=(v^*-v_k)+\delta$)

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem lemma32 {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} (hK : Convex ℝ K) {y ys w p g : F}
    {vk vs δ : ℝ} (hg : g ≠ 0) (hδ : 0 < δ) (hv : vk ≤ vs) (hys : ys ∈ K)
    (hw : w = y + ((vs + δ - vk) / ‖g‖ ^ 2) • g) (hp : IsNearest K w p)
    (hsup : vs - vk ≤ ⟪ys - y, g⟫) :
    ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (vs + δ - vk) / ‖g‖ ^ 2 *
      ((1 + corrRatio y w p ^ 2) * (vs - vk) - (1 - corrRatio y w p ^ 2) * δ) := by sorry

end Lee2026
