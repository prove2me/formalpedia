-- Prove2me | Theorems.hex_bd.hex_32.Thm_FoundationsML_MultiClass_crf_representer
-- name    : FoundationsML.MultiClass.crf_representer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:14:18.684196+00:00
-- url     : https://prove2.me/theorems/bd3250a6-0d47-4539-86ee-d2906d502e62
-- title:
--   Representer property for CRFs (9.24)
-- statement:
--   This is the representer property for Conditional Random Fields (9.24).
--
--   Let $F$ be a real inner-product space, $\Phi:\mathcal X\times\mathcal Y\to F$ a joint feature map with $\mathcal Y$ finite, $L:\mathcal Y\times\mathcal Y\to\mathbb R$ a loss, $C\in\mathbb R$, and $(x_1,y_1),\dots,(x_m,y_m)$ a sample. Write $d_{iy}=\Phi(x_i,y_i)-\Phi(x_i,y)$. For every $w\in F$ there are coefficients $\alpha_{iy}$ such that $w'=\sum_{i,y}\alpha_{iy}d_{iy}$ satisfies:
--
--   1. $\langle w',d_{jz}\rangle=\langle w,d_{jz}\rangle$ for all $j,z$;
--   2. $\|w'\|\le\|w\|$;
--   3. the CRF objective does not increase:
--   $$
--   \tfrac12\|w'\|^2+C\sum_{i=1}^m\log\sum_{y\in\mathcal Y}\exp\bigl(L(y_i,y)-\langle w',d_{iy}\rangle\bigr)\le\tfrac12\|w\|^2+C\sum_{i=1}^m\log\sum_{y\in\mathcal Y}\exp\bigl(L(y_i,y)-\langle w,d_{iy}\rangle\bigr).
--   $$
--
--   Hence, like M3N (9.22), the CRF problem (9.24), which replaces the max by the soft-max, can be solved over the span of the difference features. It therefore admits PDS kernels, which underlies the similarity between CRFs and M3N pointed out in Section 9.5.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5, p. 235, CRF problem (9.24) and its similarity with M3N (9.22), which admits PDS kernels

import Mathlib

namespace FoundationsML.MultiClass

theorem crf_representer {X Y F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype Y] {m : ℕ}
    (Φ : X → Y → F) (L : Y → Y → ℝ) (C : ℝ) (x : Fin m → X) (y : Fin m → Y) (w : F) :
    ∃ α : Fin m → Y → ℝ,
      (∀ j z, inner ℝ (∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y'))
          (Φ (x j) (y j) - Φ (x j) z) = inner ℝ w (Φ (x j) (y j) - Φ (x j) z)) ∧
      ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ≤ ‖w‖ ∧
      (1 / 2) * ‖∑ i, ∑ y', α i y' • (Φ (x i) (y i) - Φ (x i) y')‖ ^ 2 +
          C * ∑ i, Real.log (∑ y', Real.exp (L (y i) y' - inner ℝ
              (∑ i', ∑ y'', α i' y'' • (Φ (x i') (y i') - Φ (x i') y''))
              (Φ (x i) (y i) - Φ (x i) y'))) ≤
        (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, Real.log (∑ y', Real.exp (L (y i) y' -
          inner ℝ w (Φ (x i) (y i) - Φ (x i) y'))) := by sorry

end FoundationsML.MultiClass
