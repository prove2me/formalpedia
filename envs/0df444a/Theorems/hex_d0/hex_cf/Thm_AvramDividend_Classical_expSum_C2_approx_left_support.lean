-- Prove2me | Theorems.hex_d0.hex_cf.Thm_AvramDividend_Classical_expSum_C2_approx_left_support
-- name    : AvramDividend.Classical.expSum_C2_approx_left_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:34:44.190163+00:00
-- url     : https://prove2.me/theorems/d0cf3922-96c2-52f5-b878-bf8701a16d28
-- title:
--   $C^2$ approximation by exponential sums on a left half-line
-- statement:
--   Let $F:\mathbb R\to\mathbb R$ be of class $C^2$ and vanish on a left half-line: $F(y)=0$ for all $y\le R$. Then for every $M\in\mathbb R$ and every $\eta>0$ there is a finite exponential sum
--   $$g(y)=\sum_{k=0}^{N} a_k\,e^{ky}$$
--   with real coefficients $a_0,\dots,a_N$ that approximates $F$ to second order on the half-line $(-\infty,M]$:
--   $$|F(y)-g(y)|\le\eta,\qquad |F'(y)-g'(y)|\le\eta,\qquad |F''(y)-g''(y)|\le\eta\qquad\text{for all }y\le M.$$
--
--   For a spectrally negative Lévy process the exponentials $e^{ky}$, $k\ge 0$, are eigenfunctions of the generator: $\Gamma e^{k\cdot}=\psi(k)e^{k\cdot}$, where $\psi$ is the Laplace exponent. So $(\Gamma-q)g=\sum_k a_k(\psi(k)-q)e^{ky}$ exactly, and $E\,g(y+X_t)$ is explicit. This lemma lets a $C^2$ test function in the verification argument of Proposition 4(i) be replaced by such an exponential sum, with a uniform error in the generator. It is used to prove the verification inequality $v_\pi\le w$ without Itô's formula.
--
--   **Formalization Note** The approximation is uniform on the unbounded half-line $(-\infty,M]$, not only on compact sets. This uniformity is what controls the jump part of the generator, which integrates over all negative jumps.
-- source:
--   Avram, Palmowski, Pistorius, On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17 (2007), arXiv:math/0702893v1, proof of Proposition 4(i), p. 19 (approximation of the test function in the verification step; exponential functions e^{θx} are generator eigenfunctions, eq. (2.1))

import Mathlib

theorem AvramDividend.Classical.expSum_C2_approx_left_support
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (R : ℝ) (hR : ∀ y ≤ R, F y = 0)
    (M η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (a : Fin (N + 1) → ℝ), ∀ y ≤ M,
      |F y - ∑ k, a k * Real.exp ((k : ℕ) * y)| ≤ η ∧
      |deriv F y - deriv (fun z => ∑ k, a k * Real.exp ((k : ℕ) * z)) y| ≤ η ∧
      |iteratedDeriv 2 F y - iteratedDeriv 2 (fun z => ∑ k, a k * Real.exp ((k : ℕ) * z)) y| ≤ η := by sorry
