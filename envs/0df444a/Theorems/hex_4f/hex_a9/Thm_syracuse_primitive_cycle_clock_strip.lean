-- Prove2me | Theorems.hex_4f.hex_a9.Thm_syracuse_primitive_cycle_clock_strip
-- name    : syracuse_primitive_cycle_clock_strip
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:24:46.637829+00:00
-- url     : https://prove2.me/theorems/4fa91131-f073-5054-a02e-27e5708ef8b1
-- title:
--   A primitive Syracuse cycle above the floor has $H=\lceil p\log_2 3\rceil$
-- statement:
--   Let $w$ be a word of positive integers of length $p$ and letter sum $H$. Suppose $w$ is primitive, meaning that no rotation by $d$ positions with $0<d<p$ fixes it. For any word $v$ write $C(v)$ for its affine constant, defined recursively by
--   $$
--   C(\varnothing)=0,\qquad C(a\,v)=3^{|v|}+2^aC(v).
--   $$
--   Let $D=2^H-3^p>0$. Suppose $D$ divides $C(w)$, and for every cyclic rotation $v$ of $w$ suppose
--   $$
--   C(v)\ge6{,}148{,}849{,}664\,D.
--   $$
--
--   Then
--   $$
--   H\log 2-p\log 3<\frac23,\qquad 2^H<2\cdot3^p.
--   $$
--
--   In particular the odd period $p$ determines the only possible total exponent. The positive gap and the strict upper bound give
--   $$
--   H=\lceil p\log_2 3\rceil.
--   $$
--   The bound is independent of the period and of the number of runs. Primitivity matters because repeating a word multiplies its logarithmic gap.
-- source:
--   Original result, A universal logarithmic gap for primitive Syracuse cycles, theorem syracuse_primitive_cycle_clock_strip (ClockStrip/Strip.lean, lines 37–45, revision 6d2995215040c8147667ef07f1acd9420b6db3d1). The primitive word problem is https://prove2.me/theorems/7f367ea3-f244-526a-88f7-a9dfeab86ced. The rotated lower bound is explicit in this theorem. Its value is motivated by https://prove2.me/theorems/511220de-17ea-5da1-818e-6173d949ebd8.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_cycle_clock_strip (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3 ∧
      2 ^ w.sum < 2 * 3 ^ w.length := by sorry
