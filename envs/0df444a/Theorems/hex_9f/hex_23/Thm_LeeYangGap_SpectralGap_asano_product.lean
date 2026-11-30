-- Prove2me | Theorems.hex_9f.hex_23.Thm_LeeYangGap_SpectralGap_asano_product
-- name    : LeeYangGap.SpectralGap.asano_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:53.919851+00:00
-- url     : https://prove2.me/theorems/9f23f459-275f-472c-bd9d-4da8e6c54806
-- title:
--   Lee–Yang operators are closed under weighted products
-- statement:
--   For an $n$-qubit operator $K$ let $G_K(z,w)=\sum_{x,x'}K_{xx'}z^xw^{x'}$ be its generating polynomial, and say $K$ is Lee–Yang if $G_K(z,w)\neq0$ whenever all $|z_i|,|w_i|<1$. Let $D(y)=\prod_i(|0\rangle\langle0|_i+y_i|1\rangle\langle1|_i)$ be the diagonal weight operator.
--
--   If $K_1$ and $K_2$ are Lee–Yang and $|y_i|<1$ for all $i$, then
--   $$K_1\,D(y)\,K_2$$
--   is Lee–Yang.
--
--   This is the step that inserts one Trotter layer of field variables between two Lee–Yang operators in the proof of Lemma 2.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Lemma 2 (Asano contraction of matrix products)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem asano_product {n : ℕ} (K₁ K₂ : QOp n) (h₁ : IsLY K₁) (h₂ : IsLY K₂)
    (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) : IsLY (K₁ * diagWeight y * K₂) := by sorry
end LeeYangGap.SpectralGap
