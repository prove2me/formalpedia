-- Prove2me | Theorems.hex_6d.hex_b7.Thm_IDPDilation_claim_17_1_bounded
-- name    : IDPDilation.claim_17_1_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:29:07.634422+00:00
-- url     : https://prove2.me/theorems/6db78f66-1647-5912-baef-6df12afcf1b2
-- title:
--   Bounded zero-sum solution families average to solutions at $r$ (Ligthart, Claim 17.1)
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ be $m\times n$, $r\in\mathbb Z^m$, and let $E\in\mathbb Z^{m\times d}$ be an embedding of offsets. In the source $E=\begin{bmatrix}I\\O\end{bmatrix}$, so $Ez=[z;0]$. Let $B,\ell\ge0$ satisfy $(2dB+1)^d\le 2^\ell$ and put $M=2^\ell N$.
--
--   Suppose $x_1,\dots,x_k\in\mathbb Z^n$ and $z_1,\dots,z_k\in\mathbb Z^d$ satisfy
--
--   $$Ax_i=r+M\,Ez_i,\qquad \|z_i\|_\infty\le B,\qquad z_1+\dots+z_k=0,$$
--
--   and that $x^*\in\mathbb Z^n$ satisfies $Ax^*=r$. Write $x_i=x^*$ for $i>k$. Then there are an integer $\bar k\ge k$ and points $\hat x_1,\dots,\hat x_{\bar k}\in\mathbb Z^n$ with the following properties.
--
--   1. Every $\hat x_s$ is a solution at $r$: $$A\hat x_s=r\quad\text{for all }s.$$
--   2. Sums are preserved: $\sum_{s\le\bar k}\hat x_s=\sum_{i\le\bar k}x_i$, i.e. $\sum_s\hat x_s=\sum_{i\le k}x_i+(\bar k-k)x^*$.
--   3. The new points are row-wise majorized by the old ones, $[\hat x_1,\dots,\hat x_{\bar k}]\prec_r[x_1,\dots,x_{\bar k}]$. That is, for every separable convex $f(x)=\sum_jg_j(x_j)$ with convex $g_j:\mathbb R\to\mathbb R$, $$\sum_{s=1}^{\bar k}f(\hat x_s)\le\sum_{i=1}^{k}f(x_i)+(\bar k-k)\,f(x^*).$$
--
--   This is the core of Ligthart's proof of Lemma 17. Combined with Lemma 16, which bounds the offsets $z_i$, it shows that the value function $z\mapsto\min\{f(x):Ax=r+M[z;0]\}$ satisfies the discrete Jensen inequality characterizing convex extensibility.
--
--   **Formalization Note** The source states $\prec_r$ for separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$. Here the conclusion is stated for real-valued convex coordinate functions $g_j$, together with exact preservation of the sum. The source fixes $E=[I;O]$; here $E$ is an arbitrary integer matrix.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, pp. 16-17, Claim 17.1 and its proof, after the application of Lemma 16 (i.e. for right-hand-side offsets z_i with ||z_i||_inf <= B): partition into zero-sum submultisets of size <= W = (2dB+1)^d via the Graver basis of [z_1,...,z_k], pad each with copies of (x*, 0) to 2^ℓ elements, and take pairwise averages (Lemma 6) with M = 2^ℓ N. Majorization ≺_r is stated through its defining property for separable convex objectives (p. 5).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem claim_17_1_bounded (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (E : Matrix (Fin m) (Fin d) ℤ) (r : Fin m → ℤ)
    (B ℓ : ℕ) (hℓ : (2 * d * B + 1) ^ d ≤ 2 ^ ℓ) (k : ℕ) (x : Fin k → Fin n → ℤ)
    (z : Fin k → Fin d → ℤ) (hzB : ∀ i j, |z i j| ≤ (B : ℤ)) (hz : ∑ i, z i = 0)
    (hx : ∀ i, (fun a => ∑ j, A a j * x i j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • (E.mulVec (z i)))
    (xs : Fin n → ℤ) (hxs : (fun a => ∑ j, A a j * xs j) = r) :
    ∃ (K : ℕ) (y : Fin K → Fin n → ℤ), k ≤ K ∧ (∀ s, (fun a => ∑ j, A a j * y s j) = r) ∧
      ∑ s, y s = ∑ i, x i + (K - k) • xs ∧
      ∀ g : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (g j)) →
        ∑ s, ∑ j, g j (y s j) ≤ ∑ i, ∑ j, g j (x i j) + ((K - k : ℕ) : ℝ) * ∑ j, g j (xs j) := by sorry

end IDPDilation
