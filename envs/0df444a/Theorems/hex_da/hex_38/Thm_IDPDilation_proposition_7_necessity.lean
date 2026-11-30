-- Prove2me | Theorems.hex_da.hex_38.Thm_IDPDilation_proposition_7_necessity
-- name    : IDPDilation.proposition_7_necessity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:38.698255+00:00
-- url     : https://prove2.me/theorems/da38653c-c14f-5591-b55f-a852ee9452c0
-- title:
--   Proposition 7 of [Lig26], necessity: convexity of all value functions along lines forces the IDP after an $M$-dilation
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices and let $M$ be a positive integer. For $A\in\mathbb Z^{m\times n}$, a separable convex function $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ and an offset $r\in\mathbb Z^m$, consider the value function
--
--   $$h(z)=\inf\{f(x) : Ax=r+Mz,\ x\in\mathbb Z^n\},\qquad z\in\mathbb Z^m .$$
--
--   Suppose that for every $A\in\mathcal A$, every such $f$ and every $r$, the function $h$ is convex extensible along every line, i.e. for every one-dimensional affine subspace $\ell\subseteq\mathbb R^m$ there is a function with convex epigraph on $\mathbb R^m$ that agrees with $h$ on $\ell\cap\mathbb Z^m$. Then $\mathcal A$ has the IDP after an $M$-dilation: for every $A\in\mathcal A$ and $b\in\mathbb Z^m$, the polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0} : Ax=b\}$$
--
--   has the integer decomposition property.
--
--   This is the 'only if' direction of Proposition 7 of [Lig26]: periodic convex extensibility of IP value functions is exactly as strong as the IDP after dilation. In particular, lower bounds on dilation factors for the IDP transfer to lower bounds on the period in Theorem 1, as used in Proposition 22.
--
--   **Formalization Note** The value function is `FourBlockIP.FPT.valueFn` (an `EReal` infimum, allowing $-\infty$), convex extensibility is `ConvexExtensibleOnExt`, and a line is an `AffineSubspace` whose direction has rank 1. This direction needs no closure of $\mathcal A$ under inverting columns.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, p. 7, Proposition 7 and the first paragraph of its proof: 'The necessity of the IDP follows from an inductive argument on k in the definition of the IDP. The base case k = 0 is trivial. For the induction step, let x ∈ Z^n_{≥0} and b ∈ Z^m be so that Ax = kMb. Define the separable convex indicator function f by setting f(y) = 0 if 0 ≤ y ≤ x and f(y) = ∞ otherwise. Now, h(0) = 0 ... shows that h(b) ≤ (k−1)/k h(0) + 1/k h(kb) = 0 and thus that there exists an x* ∈ Z^n satisfying 0 ≤ x* ≤ x and Ax* = Mb. Now A(x − x*) = (k − 1)Mb and the induction hypothesis complete the argument.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_7_necessity (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hconv : ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (Lline : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ Lline.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ Lline}) :
    IDPAfterDilation cls M := by sorry

end IDPDilation
