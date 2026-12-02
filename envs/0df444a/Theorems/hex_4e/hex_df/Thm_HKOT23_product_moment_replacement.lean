-- Prove2me | Theorems.hex_4e.hex_df.Thm_HKOT23_product_moment_replacement
-- name    : HKOT23.product_moment_replacement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:02.892894+00:00
-- url     : https://prove2.me/theorems/4edff5a8-2ab2-5308-b7ef-fce186c598ed
-- title:
--   A telescoping bound for products of complex contractions
-- statement:
--   Let $s\subseteq I$ be finite and let $f,g:I\to\mathbb C$ satisfy $|f_i|\le1$ and $|g_i|\le1$ for every $i\in s$. Then
--   $$\left|\prod_{i\in s}f_i-\prod_{i\in s}g_i\right|\le\sum_{i\in s}|f_i-g_i|.$$
--
--   This is the product-replacement estimate used to compare independent-sample moment factors.
-- source:
--   Local proved source: [Solutions/HKOT23MomentReplacement.lean, lines 7–32](/home/krivi/internship/lean/Solutions/HKOT23MomentReplacement.lean:7) (source module Solutions.HKOT23MomentReplacement). Local product telescoping estimate for the HKOT23 Appendix C moment replacement; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.product_moment_replacement {I : Type*} (s : Finset I)
    (f g : I → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by sorry
