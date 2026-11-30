-- Prove2me | Theorems.hex_b7.hex_10.Thm_IDPDilation_lemma_17
-- name    : IDPDilation.lemma_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:05:38.039619+00:00
-- url     : https://prove2.me/theorems/b71015c4-83e3-5fbb-bfa6-7959ebb45aa8
-- title:
--   Periodic convexity of separable convex IP value functions (Ligthart, Lemma 17)
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ have $d+m'$ rows and $n$ columns, and assume the augmented matrix satisfies
--
--   $$g_\infty\Big(\begin{bmatrix}A & \begin{smallmatrix}I_d\\ O\end{smallmatrix}\end{bmatrix}\Big)\le G .$$
--
--   Put $B=(2G+1)^dG$, choose $\ell$ with $(2dB+1)^d\le2^\ell$, and set $M=2^\ell N$. Let $f(x)=\sum_{j=1}^nf_j(x_j)$ be a separable convex function with $f_j:\mathbb R\to\mathbb R\cup\{+\infty\}$, and let $r\in\mathbb Z^{d+m'}$. Define the value function $h:\mathbb Z^d\to\mathbb R\cup\{\pm\infty\}$ by
--
--   $$h(z)=\inf\Big\{f(x)\;:\;Ax=r+M\begin{bmatrix}z\\0\end{bmatrix},\ x\in\mathbb Z^n\Big\}.$$
--
--   Then $h$ is convex extensible on $\mathbb Z^d$: there is a function $F:\mathbb R^d\to\mathbb R\cup\{\pm\infty\}$ with convex epigraph such that $F(z)=h(z)$ for every $z\in\mathbb Z^d$.
--
--   This is Ligthart's periodic convexity lemma. The value function of a separable convex integer program over an IDP-after-dilation class becomes convex along any sublattice $M\mathbb Z^d$ of the right-hand sides, where the period $M$ depends only on $d$, $G$ and $N$. It is the key ingredient of the FPT algorithm for 4-block integer programming.
--
--   **Formalization Note** Rows are indexed by $\mathrm{Fin}(d+m')\cong\mathrm{Fin}\,d\oplus\mathrm{Fin}\,m'$ via `finSumFinEquiv`, and the Graver hypothesis is stated for the reindexed augmented matrix as a conformal decomposition into kernel elements of $\ell_\infty$-norm at most $G$. The period is the explicit value $M=2^\ell N$ with $(2d(2G+1)^dG+1)^d\le2^\ell$, which is the paper's choice of $\ell$ in its $O(G)^{d(d+1)}N$ bound. Values live in `EReal`. The objective is a `SepConvexExt` (coordinates never take the value $-\infty$), and convex extensibility is `ConvexExtensibleOnExt`, meaning an $F$ whose real epigraph $\{(y,t):F(y)\le t\}$ is convex.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 15 Lemma 17 (statement); proof pp. 15-19 (inequality (9), LP (11) rationality, convex extension of the value function).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT Matrix

theorem lemma_17 (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {d m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ)
    (hA : (⟨d + m', n, A⟩ : SizedMatrix) ∈ cls) (G : ℕ)
    (hG : ∀ y : Fin n ⊕ Fin d → ℤ,
      Matrix.fromCols (A.submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols (A.submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix (Fin m') (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (ℓ : ℕ) (hℓ : (2 * d * ((2 * G + 1) ^ d * G) + 1) ^ d ≤ 2 ^ ℓ) (r : Fin (d + m') → ℤ)
    (f : SepConvexExt n) :
    ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r (2 ^ ℓ * N)
      (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by sorry

end IDPDilation
