-- Prove2me | Theorems.hex_69.hex_cf.Thm_IDPDilation_theorem_20_augmented_line_convexity
-- name    : IDPDilation.theorem_20_augmented_line_convexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:18.040129+00:00
-- url     : https://prove2.me/theorems/69cfd6cc-58dd-5d00-b2a4-2c5b08ef272e
-- title:
--   Theorem 20 of [Lig26], periodic convexity step: the value function (12) of $[A,I]$ for an $n$-fold $A$ is convex extensible along every line
-- statement:
--   There is an absolute constant $c$ such that for all $r,s,\Delta\in\mathbb Z_{\ge0}$ there is a positive integer
--
--   $$M\le2^{\left(c\,(\max(r,1)+s)\,\max(\Delta,1)\right)^{\max(r,1)\,(\max(r,1)+s)}}$$
--
--   with the following property. Let $A\in\mathbb Z^{m\times n}$ be an $n$-fold matrix with $r$ global rows, $s$ local rows per block and coefficients bounded by $\Delta$ in absolute value, and let $[A,I]\in\mathbb Z^{m\times(n+m)}$ be $A$ followed by the identity. Then for every separable convex $f:\mathbb R^{n+m}\to\mathbb R\cup\{\infty\}$, every $b\in\mathbb Z^m$ and every line $L\subseteq\mathbb R^m$, the value function
--
--   $$h(z)=\inf\{f(x): [A,I]\,x=b+Mz,\ x\in\mathbb Z^{n+m}\}$$
--
--   is convex extensible on $L\cap\mathbb Z^m$.
--
--   This is the hypothesis of Lemma 18 (with $p=1$) that the proof of Theorem 20 of [Lig26] verifies for 4-block IPs with a single global variable, using Corollary 12 and Proposition 7.
--
--   **Formalization Note** $[A,I]$ is `FourBlockIP.FPT.augment A`, the $n$-fold class is `nfold r s Δ`, $h$ is `valueFn` and convex extensibility is `ConvexExtensibleOnExt`. The statement covers all of $\mathbb Z^m$ as the right-hand-side direction, which includes the directions $[z;0]$ of (12).
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 37, proof of Theorem 20: 'Corollary 12 and Proposition 7 together show that (12) is convex extensible on a 1-dimensional subspace for M = 2^{O((r+s)∆)^{r(r+s)}}', where (12) is h(z) = min{f(x) | [A, I]x = r + M[z; 0], x ∈ Z^{n+m}} from Lemma 18 (p. 20) and A = [B1 ... Bn; D1 ...; Dn].

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem theorem_20_augmented_line_convexity : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ,
    0 < M ∧ M ≤ 2 ^ ((c * (max r 1 + s) * max delta 1) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (f : SepConvexExt (n + m)) (b : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn (augment A) f b M) {z | castVec z ∈ L} := by sorry

end IDPDilation
