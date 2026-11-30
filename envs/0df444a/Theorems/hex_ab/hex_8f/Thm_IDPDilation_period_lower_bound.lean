-- Prove2me | Theorems.hex_ab.hex_8f.Thm_IDPDilation_period_lower_bound
-- name    : IDPDilation.period_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:24:56.497942+00:00
-- url     : https://prove2.me/theorems/ab8f2801-d58c-50b5-980d-f8d7d3ac27ff
-- title:
--   Periodic convexity needs a period $\ge \mathrm{lcm}(1,\dots,\Gamma)$ (Ligthart, Prop. 23)
-- statement:
--   This is the lower-bound construction behind Proposition 23: the period of periodic convexity of an integer-programming value function can be forced to be superpolynomial in $\Delta$, already with two constraint rows.
--
--   Let $\Gamma\ge 0$ and put $L=\mathrm{lcm}(1,\dots,\Gamma)$ (so $L=1$ when $\Gamma=0$). Consider the $2\times\Gamma$ integer matrix $A$ whose $i$-th column is
--
--   $$A_i=\begin{pmatrix} i\\ i^2\end{pmatrix},\qquad i=1,\dots,\Gamma,$$
--
--   so its entries are bounded by $\Delta=\Gamma^2$, and the linear objective with coefficients $c_i=L^{\Gamma-i}$. Let
--
--   $$h(b)=\min\{c^\top x : Ax=b,\ x\in\mathbb Z^{\Gamma}_{\ge 0}\}\qquad(b\in\mathbb Z^2)$$
--
--   be its value function (with $\min\emptyset=+\infty$). Let $M\ge 1$ be an integer such that $h$ is convex extensible along every line on $M\mathbb Z^2$: for every affine line $\ell\subseteq\mathbb R^2$, there is a convex function $F:\mathbb R^2\to[-\infty,+\infty]$ with $F(Mz)=h(Mz)$ for every $z\in\mathbb Z^2$ with $z\in\ell$. Then
--
--   $$M\ \ge\ \mathrm{lcm}(1,\dots,\Gamma).$$
--
--   Since $\mathrm{lcm}(1,\dots,\Gamma)=2^{\Omega(\Gamma)}$ and $\Gamma=\lfloor\sqrt\Delta\rfloor$, the period must be $2^{\Omega(\sqrt\Delta)}$. This shows that the dilation in the periodic-convexity theorems cannot be polynomial in $\Delta$, even for $m=2$.
--
--   **Formalization Note** The objective is a separable convex function `f : SepConvexExt Γ` whose coordinate functions are $x\mapsto c_jx$ for $x\ge0$ and $+\infty$ for $x<0$, which encodes the nonnegativity constraint; indices are 0-based, so $c_j=L^{\Gamma-1-j}$ for $j\in\{0,\dots,\Gamma-1\}$. The value function on the lattice $M\mathbb Z^2$ is `valueFn A f 0 M z` $=h(Mz)$, and convex extensibility along a line is `ConvexExtensibleOnExt` on the integer points $z$ lying on a one-dimensional affine subspace of $\mathbb R^2$ (lines in $z$-coordinates correspond to lines on $M\mathbb Z^2$).
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 31, Proposition 23 and its proof (the explicit instance with columns A_i = (i, i^2), c_i = L^{Γ-i}, L = lcm{1,...,Γ}, Γ = ⌊√Δ⌋).

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem period_lower_bound (Γ : ℕ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    (Finset.Icc 1 Γ).lcm id ≤ M := by sorry

end IDPDilation
