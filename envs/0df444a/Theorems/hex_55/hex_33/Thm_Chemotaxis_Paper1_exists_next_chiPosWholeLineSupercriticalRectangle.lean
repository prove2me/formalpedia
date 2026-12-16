-- Prove2me | Theorems.hex_55.hex_33.Thm_Chemotaxis_Paper1_exists_next_chiPosWholeLineSupercriticalRectangle
-- name    : Chemotaxis.Paper1.exists_next_chiPosWholeLineSupercriticalRectangle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:09.406882+00:00
-- url     : https://prove2.me/theorems/5533e981-bbca-5f63-a4c7-ee0cb4d2f794
-- title:
--   Conditional refinement of a supercritical whole-line rectangle
-- statement:
--   Let $m$, $\alpha$, and $\gamma$ be real exponents of the parabolic–elliptic chemotaxis system, each at least $1$, with $\alpha$ the logistic exponent. Let $\chi$ be the real chemotactic sensitivity. This result is conditional on $0<\chi<1/2$, the supercritical relation $\alpha>m+\gamma-1$, and the Cauchy upper-bound regime. That regime allows either $\chi\le 0$ or $\chi\ge 0$ together with either $\alpha>m+\gamma-1$ or both $\chi<1$ and $\alpha=m+\gamma-1$.
--
--   Let $u_0$ be bounded and uniformly continuous on the real line, with $u_0(x)\ge 0$ for every spatial point $x\in\mathbb R$. Assume there are real numbers $a>0$ and $b$ such that $u_0(x)\ge a$ for every $x\le b$. Write $u(t,x)$ for the density of the corresponding global whole-line Cauchy solution at time $t$ and position $x$. There are no spatial boundary conditions. Let $G\ge 0$ and $\delta>0$ be real numbers, and assume $u(t,x)\le G$ for every $t\ge 0$ and every $x\in\mathbb R$. The number $\delta$ is the tolerance in the two refinement inequalities.
--
--   Suppose an initial rectangle has real lower bound $\ell_0$, upper bound $M_0$, and starting time $T_0$. Assume $0<\ell_0<1<M_0$ and $M_0^\alpha<2$, that its scalar lower and upper barrier margins are both strictly positive, and that $\ell_0\le u(t,x)\le M_0$ for every $t\ge T_0$ and every $x\in\mathbb R$. Then there exist a real lower bound $\ell_1$, upper bound $M_1$, and starting time $T_1$ with the following properties.
--
--   1. The new rectangle satisfies $0<\ell_1<1<M_1$ and has strictly positive scalar margins for both barriers. For every $t\ge T_1$ and every $x\in\mathbb R$, it satisfies $\ell_1\le u(t,x)\le M_1$.
--
--   2. The new rectangle retains the strict restriction $M_1^\alpha<2$ on the upper bound.
--
--   3. The new lower bound is no smaller and the new upper bound is no larger. The lower barrier inequality uses the old upper bound, while the upper barrier inequality uses the new upper bound.
--   $$
--   \begin{gathered}
--   \ell_0\le\ell_1,\qquad M_1\le M_0,\\
--   1-\ell_1^\alpha\le\chi\ell_1^{m-1}(M_0^\gamma-\ell_1^\gamma)+\delta,\\
--   M_1^\alpha-1\le\chi M_1^{m-1}(M_1^\gamma-\ell_1^\gamma)+\delta.
--   \end{gathered}
--   $$
--
--   The result supplies one step of the coupled barrier iteration in the supercritical regime. It replaces a given eventual whole-line rectangle by a nested one that retains both strict margins and the strict upper-bound restriction while satisfying the two inequalities with the prescribed tolerance.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosSupercriticalRectangle.lean, lines 767-977, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_84.hex_db.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem Chemotaxis.Paper1.exists_next_chiPosWholeLineSupercriticalRectangle
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {G δ : ℝ} (hG : 0 ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hδ : 0 < δ)
    (old : ChiPosWholeLineSupercriticalRectangle p (wholeLineCauchyGlobalU p u₀)) :
    Nonempty {new : ChiPosWholeLineSupercriticalRectangle p
        (wholeLineCauchyGlobalU p u₀) //
      ChiPosWholeLineRectangleStep p δ
        old.toChiPosWholeLineRectangle new.toChiPosWholeLineRectangle} := by sorry
