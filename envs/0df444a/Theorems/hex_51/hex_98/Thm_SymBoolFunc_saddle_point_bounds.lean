-- Prove2me | Theorems.hex_51.hex_98.Thm_SymBoolFunc_saddle_point_bounds
-- name    : SymBoolFunc.saddle_point_bounds
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.441041+00:00
-- url     : https://prove2.me/theorems/51989407-5b0b-512c-b644-3285bf787332
-- title:
--   Saddle-point bounds (7.4) on the circles $|z|=q_t^{\pm1}$
-- statement:
--   Let $n,t$ be integers with $1\le t$ and $2t<n$. Put $q_t=t/(n-t)$, $u=n-2t$, and let $x(z)=n(1+z)/(1-z)$ be the Möbius coordinate. Then
--   $$(1+q_t)^n\le(n+1)\binom nt q_t^{\,t},\qquad (1+q_t^{-1})^n\le(n+1)\binom nt q_t^{-(n-t)},$$
--   and moreover
--   1. $x(-q_t)=u$;
--   2. $x(-1/q_t)=-u$.
--
--   With Cauchy's estimate on the circles $|z|=q_t$ and $|z|=1/q_t$, these bounds turn estimates of generating functions into coefficient bounds normalized by $\binom nt$. They are used in Steps 2 and 4 of Theorem 9.2 and in the root count of Section 8.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.1, equation (7.4) (eq:saddle-point-bounds). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleWeights.lean#L355-L411

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

namespace SymBoolFunc

open Polynomial Finset

theorem saddle_point_bounds {n t : ℕ} (ht : 1 ≤ t) (htn : 2 * t < n) :
    (1 + (t : ℝ) / (n - t)) ^ n ≤ (n + 1) * n.choose t * ((t : ℝ) / (n - t)) ^ t ∧
    (1 + ((t : ℝ) / (n - t))⁻¹) ^ n ≤
      (n + 1) * n.choose t * (((t : ℝ) / (n - t))⁻¹) ^ (n - t) ∧
    xCoord n (-((t : ℂ) / (n - t))) = ((n - 2 * t : ℕ) : ℂ) ∧
    xCoord n (-((t : ℂ) / (n - t))⁻¹) = -((n - 2 * t : ℕ) : ℂ) := by sorry

end SymBoolFunc
