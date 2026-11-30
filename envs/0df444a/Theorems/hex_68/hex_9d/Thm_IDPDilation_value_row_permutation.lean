-- Prove2me | Theorems.hex_68.hex_9d.Thm_IDPDilation_value_row_permutation
-- name    : IDPDilation.value_row_permutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:58:12.500132+00:00
-- url     : https://prove2.me/theorems/689d2a46-0c81-592a-8f89-ea60d1b2ce30
-- title:
--   Permuting the rows of $[A,b]$ does not change IP value functions or their convex extensibility
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$, let $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$ be separable convex, $r\in\mathbb Z^m$, $M\in\mathbb Z_{\ge0}$, and let $\tau$ be a permutation of the rows $[m]$. Write $A^\tau$ for the matrix with rows $A^\tau_i=A_{\tau(i)}$ and $r^\tau_i=r_{\tau(i)}$, and let
--
--   $$h(z)=\inf\{f(x):Ax=r+Mz,\ x\in\mathbb Z^n\},\qquad h^\tau(w)=\inf\{f(x):A^\tau x=r^\tau+Mw,\ x\in\mathbb Z^n\}.$$
--
--   Then:
--
--   1. $h^\tau(z\circ\tau)=h(z)$ for every $z\in\mathbb Z^m$;
--   2. if $h$ is convex extensible on a set $S\subseteq\mathbb Z^m$, then $h^\tau$ is convex extensible on $\{z\circ\tau: z\in S\}$.
--
--   This justifies the step in the proof of Theorem 21 of [Lig26] where the rows of the mixed integer program are permuted into the block form $[X_R\ 0;\ Y_R\ Y_Z;\ 0\ X_Z]$ without loss of generality.
--
--   **Formalization Note** $A^\tau$ is `A.submatrix τ id`, $h$ is `FourBlockIP.FPT.valueFn`, and convex extensibility is `ConvexExtensibleOnExt`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 38, proof of Theorem 21: 'By permuting the rows of [A_R, A_Z, b], we may write [A_R, A_Z, b] = [X_R 0 b_R; Y_R Y_Z b*; 0 X_Z b_Z]'. Value function h(z) = min{f(x) | Ax = r + Mz, x ∈ Z^n} as on p. 6.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem value_row_permutation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f : SepConvexExt n)
    (r : Fin m → ℤ) (M : ℕ) (τ : Fin m ≃ Fin m) (z : Fin m → ℤ) :
    valueFn (A.submatrix τ id) f (r ∘ τ) M (z ∘ τ) = valueFn A f r M z ∧
    (∀ S : Set (Fin m → ℤ), ConvexExtensibleOnExt (valueFn A f r M) S →
      ConvexExtensibleOnExt (valueFn (A.submatrix τ id) f (r ∘ τ) M)
        ((fun w => w ∘ τ) '' S)) := by sorry

end IDPDilation
