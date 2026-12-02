-- Prove2me | Theorems.hex_67.hex_69.Thm_HKOT23_ordered_sum_power
-- name    : HKOT23.ordered_sum_power
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:02.36115+00:00
-- url     : https://prove2.me/theorems/6769bcf6-3ff0-54e3-9429-2503c0b7c908
-- title:
--   Ordered word expansion of a power of a finite sum
-- statement:
--   Let $I$ be finite, let $R$ be a possibly noncommutative semiring, let $A_i\in R$ for $i\in I$, and let $k\in\mathbb N$. Then
--   $$\left(\sum_{i\in I}A_i\right)^k=\sum_{w:\{0,\ldots,k-1\}\to I}A_{w_0}A_{w_1}\cdots A_{w_{k-1}}.$$
--
--   The products retain the displayed word order, with the empty product equal to $1$. This gives the noncommutative expansion used for matrix estimator moments.
-- source:
--   Local Lean source: `Solutions/HKOT23OrderedExpansion.lean`, lines 7–25 (module `Solutions.HKOT23OrderedExpansion`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.ordered_sum_power {I R : Type*} [Fintype I] [Semiring R]
    (A : I → R) (k : ℕ) :
    (∑ i, A i)^k = ∑ word : Fin k → I, (List.ofFn (fun q => A (word q))).prod := by sorry
