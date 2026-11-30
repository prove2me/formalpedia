-- Prove2me | Theorems.hex_6e.hex_43.Thm_IDPDilation_proposition_7
-- name    : IDPDilation.proposition_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:09:46.186591+00:00
-- url     : https://prove2.me/theorems/6e430544-3fba-5e4a-9346-baed54cc37ef
-- title:
--   Proposition 7 of [Lig26]: IDP after an $M$-dilation $\iff$ all value functions are convex extensible along lines
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices that is closed under inverting columns, and let $M$ be a positive integer. Then the following are equivalent:
--
--   1. $\mathcal A$ has the IDP after an $M$-dilation, i.e. for every $A\in\mathcal A\cap\mathbb Z^{m\times n}$ and $b\in\mathbb Z^m$ the polyhedron $M\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ has the integer decomposition property;
--   2. for every $A\in\mathcal A\cap\mathbb Z^{m\times n}$, every separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ and every offset $r\in\mathbb Z^m$, the value function
--   $$h(z)=\inf\{f(x): Ax=r+Mz,\ x\in\mathbb Z^n\}$$
--   is convex extensible along every line, i.e. on $L\cap\mathbb Z^m$ for every one-dimensional affine subspace $L\subseteq\mathbb R^m$.
--
--   This is the characterization connecting the integer decomposition property after dilation with periodic convexity of IP value functions, which underlies Theorem 1 and the lower bound of Proposition 22 in [Lig26].
--
--   **Formalization Note** $h$ is `FourBlockIP.FPT.valueFn` (an `EReal` infimum) and convex extensibility is `ConvexExtensibleOnExt`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, pp. 7-8, Proposition 7: 'Let A be a class of constraint matrices that is closed under inverting columns. Then A has the IDP after an M-dilation if and only if the value function h : Z^m → R ∪ {∞} given by h(z) = min{f(x) | Ax = r + Mz, x ∈ Z^n} is convex extensible on any line for any separable convex f : R^n → R ∪ {∞} and offset vector r ∈ Z^m.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_7 (cls : MatrixClass) (hcls : ClosedUnderInvertingColumns cls)
    (M : ℕ) (hM : 0 < M) :
    IDPAfterDilation cls M ↔
      ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
        ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
          Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} := by sorry

end IDPDilation
