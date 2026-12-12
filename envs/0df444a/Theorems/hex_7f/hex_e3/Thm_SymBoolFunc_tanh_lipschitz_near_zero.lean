-- Prove2me | Theorems.hex_7f.hex_e3.Thm_SymBoolFunc_tanh_lipschitz_near_zero
-- name    : SymBoolFunc.tanh_lipschitz_near_zero
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:02.834973+00:00
-- url     : https://prove2.me/theorems/7fe39c16-e01f-5243-a1ae-9fd2df7c098d
-- title:
--   Lemma 3.4(a) (Coordinates near $-1$ are bi-Lipschitz)
-- statement:
--   Let $n\ge0$ be an integer and let $\zeta_1,\zeta_2\in\mathbb C$ satisfy $|\zeta_1|\le 1/5$ and $|\zeta_2|\le1/5$. Then
--   $$0.48\,n\,|\zeta_1-\zeta_2|\;\le\;\bigl|n\tanh(\zeta_1/2)-n\tanh(\zeta_2/2)\bigr|\;\le\;0.52\,n\,|\zeta_1-\zeta_2| .$$
--
--   Since the coordinate of $\lambda=-e^{\zeta}$ is $x_\lambda=-n\tanh(\zeta/2)$, this says that, near $\lambda=-1$, the map from the logarithmic coordinate $\zeta$ to the coordinate $x_\lambda$ is close to multiplication by $-n/2$. It is used to compare distances between roots near $-1$ with distances between their coordinates (Section 8).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.5, Lemma 3.4(a). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Coordinates.lean#L167-L216

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates

namespace SymBoolFunc

open Complex
open scoped Real

theorem tanh_lipschitz_near_zero (n : ℕ) {ζ₁ ζ₂ : ℂ} (h₁ : ‖ζ₁‖ ≤ 1 / 5) (h₂ : ‖ζ₂‖ ≤ 1 / 5) :
    0.48 * n * ‖ζ₁ - ζ₂‖ ≤ ‖(n : ℂ) * Complex.tanh (ζ₁ / 2) - n * Complex.tanh (ζ₂ / 2)‖ ∧
      ‖(n : ℂ) * Complex.tanh (ζ₁ / 2) - n * Complex.tanh (ζ₂ / 2)‖ ≤ 0.52 * n * ‖ζ₁ - ζ₂‖ := by sorry

end SymBoolFunc
