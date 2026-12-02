-- Prove2me | Theorems.hex_5e.hex_73.Thm_HKOT23_source_logarithmic_order
-- name    : HKOT23.source_logarithmic_order
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:03.371818+00:00
-- url     : https://prove2.me/theorems/5e73434a-07eb-51b1-b0e2-6e2c8db686a1
-- title:
--   An explicit logarithmic moment order meets the probability budget
-- statement:
--   Let $d\ge1$ be an integer and define the natural-number ceiling
--   $$p=\left\lceil204(\log d+1)\right\rceil.$$
--   Then
--   $$0<p\le204d,\qquad\log\left(\frac{4d}{1/d^{100}}\right)\le p\log16.$$
--   Here $\log$ denotes the natural logarithm.
--
--   This selects a logarithmic trace-moment order that is small enough for the dimension budget and large enough for failure probability $d^{-100}$.
-- source:
--   Local proved source: [Solutions/HKOT23LogarithmicOrder.lean, lines 7–45](/home/krivi/internship/lean/Solutions/HKOT23LogarithmicOrder.lean:7) (source module Solutions.HKOT23LogarithmicOrder). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.source_logarithmic_order (d : ℕ) (hd : 0 < d) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    0 < p ∧ p ≤ 204*d ∧
      Real.log (4*(d:ℝ)/(1/(d:ℝ)^100)) ≤ (p:ℝ)*Real.log 16 := by sorry
