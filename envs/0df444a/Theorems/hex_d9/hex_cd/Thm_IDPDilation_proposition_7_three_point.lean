-- Prove2me | Theorems.hex_d9.hex_cd.Thm_IDPDilation_proposition_7_three_point
-- name    : IDPDilation.proposition_7_three_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:49.888989+00:00
-- url     : https://prove2.me/theorems/d9cde78c-10af-4ac5-b20b-24da58b3dcaa
-- title:
--   Proposition 7 of [Lig26]: the three-point convexity inequality for IP value functions under the IDP after dilation
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $M$-dilation, $M\ge1$. Let $A\in\mathcal A\cap\mathbb Z^{m\times n}$, let $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ be separable convex, $r\in\mathbb Z^m$, and
--
--   $$h(z)=\inf\{f(x): Ax=r+Mz,\ x\in\mathbb Z^n\}\in\mathbb R\cup\{\pm\infty\}.$$
--
--   If $z_A,z_B,z\in\mathbb Z^m$ and $\lambda\in[0,1]$ satisfy $z=\lambda z_A+(1-\lambda)z_B$, then for all real $t_A\ge h(z_A)$ and $t_B\ge h(z_B)$,
--
--   $$h(z)\le\lambda t_A+(1-\lambda)t_B .$$
--
--   Equivalently, $h(z)\le\lambda h(z_A)+(1-\lambda)h(z_B)$ whenever the right-hand side is defined, including the cases where infima are not attained or equal $-\infty$. This is the inequality established in the sufficiency part of the proof of Proposition 7 of [Lig26].
--
--   **Formalization Note** $h$ is `FourBlockIP.FPT.valueFn` (an `EReal` infimum). Instead of $\lambda h(z_A)+(1-\lambda)h(z_B)$ the statement bounds $h(z)$ by every real convex combination of upper bounds, which avoids $\infty-\infty$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, pp. 7-8, Proposition 7, proof of sufficiency: 'we need to show that for any zA, zB ∈ Z^m and λ ∈ [0,1] so that z* = λzA + (1−λ)zB ∈ Z^m, it holds that h(z*) ≤ λh(zA) + (1−λ)h(zB). For z* to be integral, it must hold that λ(zA − zB) ∈ Z^m ... λ is equal to a rational number (k−p)/k ... b := (zB − zA)/k ∈ Z^m is integral ... we may assume that h(zA), h(zB) > −∞ because the unbounded case reduces to the bounded case as argued at the end of the proof of Lemma 17', followed by (8)-(9).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_7_three_point (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (f : SepConvexExt n) (r : Fin m → ℤ) (zA zB z : Fin m → ℤ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hz : castVec z = α • castVec zA + (1 - α) • castVec zB) (tA tB : ℝ)
    (htA : valueFn A f r M zA ≤ (tA : EReal)) (htB : valueFn A f r M zB ≤ (tB : EReal)) :
    valueFn A f r M z ≤ ((α * tA + (1 - α) * tB : ℝ) : EReal) := by sorry

end IDPDilation
