-- Prove2me | Theorems.hex_a7.hex_d6.Thm_SymBoolFunc_choose_mul_pow_le_at_mode
-- name    : SymBoolFunc.choose_mul_pow_le_at_mode
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.985456+00:00
-- url     : https://prove2.me/theorems/a7d6d609-913e-5f35-851c-d125736853c9
-- title:
--   The binomial terms $\binom nk q_t^k$ peak at $k=t$
-- statement:
--   Let $0\le t<n$ be integers and put $q_t=t/(n-t)$. Then for every integer $0\le k\le n$,
--   $$\binom nk q_t^{\,k}\le\binom nt q_t^{\,t}$$
--   (with the convention $0^0=1$).
--
--   This is the unimodality fact behind the saddle-point bounds (7.4): the terms of $(1+q_t)^n=\sum_k\binom nkq_t^{\,k}$ increase up to $k=t$ and decrease after it.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.1, auxiliary to equation (7.4) (eq:saddle-point-bounds). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleWeights.lean#L283-L353

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

namespace SymBoolFunc

open Polynomial Finset

theorem choose_mul_pow_le_at_mode {n t : ℕ} (htn : t < n) (k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * ((t : ℝ) / (n - t)) ^ k ≤ n.choose t * ((t : ℝ) / (n - t)) ^ t := by sorry

end SymBoolFunc
