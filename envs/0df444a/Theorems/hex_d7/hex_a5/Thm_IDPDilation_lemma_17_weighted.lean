-- Prove2me | Theorems.hex_d7.hex_a5.Thm_IDPDilation_lemma_17_weighted
-- name    : IDPDilation.lemma_17_weighted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:43:07.044402+00:00
-- url     : https://prove2.me/theorems/d7a55fb6-fe03-51c6-a16b-820c0ed67910
-- title:
--   Periodic convexity of separable convex IP value functions with rational multipliers (Ligthart, Lemma 17, inequality (9))
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ have $d+m'$ rows and $n$ columns, with $g_\infty\Big(\begin{bmatrix}A & \begin{smallmatrix}I_d\\ O\end{smallmatrix}\end{bmatrix}\Big)\le G$. Let $B=(2G+1)^dG$, choose $\ell$ with $(2dB+1)^d\le2^\ell$, and put $M=2^\ell N$. Let $f(x)=\sum_jg_j(x_j)$ with convex $g_j:\mathbb R\to\mathbb R$, and let $r\in\mathbb Z^{d+m'}$.
--
--   Let $w_1,\dots,w_k\in\mathbb Z_{\ge0}$ be weights with $W=\sum_iw_i>0$. Suppose $x_i\in\mathbb Z^n$ and $z_i\in\mathbb Z^d$ satisfy
--
--   $$Ax_i=r+M\,[z_i;0]\quad(i\in[k]),\qquad\sum_{i=1}^kw_i\,z_i=0 .$$
--
--   Then for every $\varepsilon>0$ there is $\hat x\in\mathbb Z^n$ with $A\hat x=r$ and
--
--   $$W\,f(\hat x)\le\sum_{i=1}^kw_i\,f(x_i)+\varepsilon .$$
--
--   Equivalently, the value function $h(z)=\inf\{f(x):Ax=r+M[z;0],\ x\in\mathbb Z^n\}$ satisfies the weighted Jensen inequality
--
--   $$h\Big(\sum_i\lambda_iz_i\Big)\le\sum_i\lambda_ih(z_i)\qquad\text{for rational convex multipliers }\lambda_i=w_i/W\text{ with }\sum_i\lambda_iz_i=0 .$$
--
--   The condition $\sum_i\lambda_iz_i=0$ is the translated form; the general case of an integral average reduces to it by translating $r$. This is inequality (9) of Ligthart's proof of the periodic convexity lemma (Lemma 17), restricted to rational multipliers and finite objectives. Convex extensibility of $h$ on $\mathbb Z^d$ follows from this inequality by the rationality of the linear program (11).
--
--   **Formalization Note** Rows are indexed by $\mathrm{Fin}(d+m')\cong\mathrm{Fin}\,d\oplus\mathrm{Fin}\,m'$ via `finSumFinEquiv`. The Graver hypothesis is stated for the reindexed augmented matrix, and the objective is real-valued.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 15 Lemma 17; p. 17-18 inequality (9) h(Σ λ_i z_i) <= Σ λ_i h(z_i) for positive convex multipliers with integral average, here for rational multipliers λ_i = w_i / Σ w (after the translation z* = 0 of (10)), finite real-valued separable convex objective. The proof repeats each point w_i times ('z_i appears k λ̃_i times') and applies the uniform-weight case.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT Matrix

theorem lemma_17_weighted (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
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
    (k : ℕ) (w : Fin k → ℕ) (hw : 0 < ∑ i, w i) (x : Fin k → Fin n → ℤ) (z : Fin k → Fin d → ℤ)
    (hz : ∑ i, w i • z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) =
      r + ((2 ^ ℓ * N : ℕ) : ℤ) • (fun a => Sum.elim (z i) (0 : Fin m' → ℤ) (finSumFinEquiv.symm a)))
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ xh : Fin n → ℤ, (fun a => ∑ j, A a j * xh j) = r ∧
      ((∑ i, w i : ℕ) : ℝ) * ∑ j, g j (xh j) ≤ ∑ i, (w i : ℝ) * ∑ j, g j (x i j) + ε := by sorry

end IDPDilation
