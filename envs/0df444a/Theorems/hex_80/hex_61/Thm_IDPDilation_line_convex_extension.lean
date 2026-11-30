-- Prove2me | Theorems.hex_80.hex_61.Thm_IDPDilation_line_convex_extension
-- name    : IDPDilation.line_convex_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:53.913775+00:00
-- url     : https://prove2.me/theorems/8061351a-fc9d-4508-8661-efef4f2996fc
-- title:
--   A function on the lattice points of a line that satisfies the three-point convexity inequality is convex extensible on that line
-- statement:
--   Let $L\subseteq\mathbb R^m$ be a line, i.e. an affine subspace of dimension $1$, and let $S=L\cap\mathbb Z^m$. Let $h:\mathbb Z^m\to\mathbb R\cup\{\pm\infty\}$ satisfy the three-point inequality on $S$: whenever $z_A,z_B,z\in S$, $\lambda\in[0,1]$ and $z=\lambda z_A+(1-\lambda)z_B$, then
--
--   $$h(z)\le\lambda t_A+(1-\lambda)t_B\qquad\text{for all real } t_A\ge h(z_A),\ t_B\ge h(z_B).$$
--
--   Then $h$ is convex extensible on $S$: there is $F:\mathbb R^m\to\mathbb R\cup\{\pm\infty\}$ with convex epigraph $\{(x,t):F(x)\le t\}$ and $F(z)=h(z)$ for all $z\in S$.
--
--   This is the one-dimensional step that turns the discrete convexity inequality for IP value functions into convex extensibility along lines in Proposition 7 of [Lig26]. It holds for arbitrary extended-real functions; no finiteness is assumed.
--
--   **Formalization Note** Convex extensibility is `ConvexExtensibleOnExt` (values $\pm\infty$ allowed), and a line is an `AffineSubspace` whose direction has rank 1.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, pp. 7-8, Proposition 7: convex extensibility along a line (1-dimensional affine subspace) is deduced in the proof from the inequality h(z*) ≤ λh(zA) + (1−λ)h(zB) for all lattice points zA, zB, z* = λzA + (1−λ)zB on the line. Definition of convex extensibility: p. 3 of the same paper.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem line_convex_extension {m : ℕ} (h : (Fin m → ℤ) → EReal)
    (L : AffineSubspace ℝ (Fin m → ℝ)) (hL : Module.finrank ℝ L.direction = 1)
    (h3 : ∀ zA zB z : Fin m → ℤ, castVec zA ∈ L → castVec zB ∈ L → castVec z ∈ L →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → castVec z = α • castVec zA + (1 - α) • castVec zB →
      ∀ tA tB : ℝ, h zA ≤ (tA : EReal) → h zB ≤ (tB : EReal) →
        h z ≤ ((α * tA + (1 - α) * tB : ℝ) : EReal)) :
    ConvexExtensibleOnExt h {z | castVec z ∈ L} := by sorry

end IDPDilation
