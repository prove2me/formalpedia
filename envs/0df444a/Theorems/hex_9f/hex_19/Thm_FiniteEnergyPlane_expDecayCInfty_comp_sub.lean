-- Prove2me | Theorems.hex_9f.hex_19.Thm_FiniteEnergyPlane_expDecayCInfty_comp_sub
-- name    : FiniteEnergyPlane.expDecayCInfty_comp_sub
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:42:05.239501+00:00
-- url     : https://prove2.me/theorems/9f1962ec-9ada-5ef5-9548-5b636e33beb2
-- title:
--   Exponential convergence to a periodic limit is preserved by composition with a smooth map
-- statement:
--   Let $E$ be a finite-dimensional real normed space, $F$ a real Banach space, $U\subset E$ open and $G:E\to F$ smooth on $U$. Let $g:\mathbb R\to U$ be smooth and $1$-periodic, $b>0$, and let $f:\mathbb R^2\to E$ be such that $f(s,t)-g(t)$ decays like $e^{-bs}$ in $C^\infty$. Then $G(f(s,t))-G(g(t))$ decays like $e^{-bs}$ in $C^\infty$. Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: transfers exponential asymptotics of a curve on a cylindrical end to nonlinear expressions in it. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the values of $G$ outside $U$ are irrelevant, since $f(s,t)\in U$ for large $s$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Exponential `C^∞` convergence on a cylindrical end is preserved by smooth maps. Let `g` be smooth
and `1`-periodic with values in an open set `U` on which `G` is smooth, and let `f(s, t) - g(t)` decay
like `e^{-bs}` in `C^∞`, `b > 0`. Then `G(f(s, t)) - G(g(t))` decays like `e^{-bs}` in `C^∞`. -/
theorem expDecayCInfty_comp_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (U : Set E) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (b : ℝ) (hb : 0 < b)
    (g : ℝ → E) (hg : ContDiff ℝ ∞ g) (hgper : Function.Periodic g 1) (hgU : ∀ t, g t ∈ U)
    (f : ℝ × ℝ → E) (hf : ExpDecayCInfty (fun p : ℝ × ℝ => f p - g p.2) b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => G (f p) - G (g p.2)) b := by
  sorry

end FiniteEnergyPlane
