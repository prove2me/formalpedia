-- Prove2me | Theorems.hex_b3.hex_c9.Thm_FullHolant_Supplement_lemma_F_6_11_eigenvalue_ratio
-- name    : FullHolant.Supplement.lemma_F_6_11_eigenvalue_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:17:20.029708+00:00
-- url     : https://prove2.me/theorems/b3c9d39e-040c-5e21-90c4-f526553b3852
-- title:
--   Lemma F.6.11 (eigenvalue ratio) — projective order $m$ means the eigenvalue ratio is a primitive $m$-th root of unity
-- statement:
--   Let $\lambda_1, \lambda_2 \in \mathbb C^\times$, and call a $2\times2$ matrix scalar if it is a multiple of the identity. Up to conjugation, a nonsingular $2\times2$ complex matrix is either diagonalizable, $\operatorname{diag}(\lambda_1, \lambda_2)$, or a Jordan block $\begin{pmatrix}\lambda_1 & 1\\ 0 & \lambda_1\end{pmatrix}$.
--
--   1. For every $m \ge 0$, $\operatorname{diag}(\lambda_1,\lambda_2)^m$ is scalar if and only if $(\lambda_1/\lambda_2)^m = 1$.
--   2. For $m \ge 1$, the projective class $[\operatorname{diag}(\lambda_1, \lambda_2)]$ has order exactly $m$ in $\mathrm{PGL}_2(\mathbb C)$ (the $m$-th power is scalar and no smaller positive power is) if and only if $\lambda_1/\lambda_2$ is a primitive $m$-th root of unity.
--   3. For $m \ge 1$, no power $\begin{pmatrix}\lambda_1 & 1\\ 0 & \lambda_1\end{pmatrix}^m$ is scalar, so a Jordan block never has finite projective order.
--
--   In the termination argument for strict updates, this identifies the projective order of a transfer with the multiplicative order of its eigenvalue ratio. Since the eigenvalues lie in an extension of degree at most two of the number field $L_0$, this gives $\varphi(m) \le 2[L_0:\mathbb Q]$, and hence only finitely many projective element orders.
--
--   **Formalization Note.** Matrices are `Matrix (Fin 2) (Fin 2) ℂ`; scalar means equal to `c • 1` for some $c \in \mathbb C$. The diagonal matrix is `Matrix.diagonal ![λ₁, λ₂]`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.11 ('If [T] ∈ PGL2(L0) has projective order m, the ratio of the two eigenvalues of T is a primitive m-th root of unity ζm'), p.F-35 (PDF p.53).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_11_eigenvalue_ratio
    (l₁ l₂ : ℂ) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    (∀ m : ℕ, (∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      (l₁ / l₂) ^ m = 1) ∧
    (∀ m : ℕ, 0 < m →
      (((∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ∀ k : ℕ, 0 < k → k < m →
          ¬ ∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      IsPrimitiveRoot (l₁ / l₂) m)) ∧
    (∀ m : ℕ, 0 < m → ¬ ∃ c : ℂ, (!![l₁, 1; 0, l₁]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by sorry

end FullHolant.Supplement
