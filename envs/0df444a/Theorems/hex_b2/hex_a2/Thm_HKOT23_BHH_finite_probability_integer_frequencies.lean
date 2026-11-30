-- Prove2me | Theorems.hex_b2.hex_a2.Thm_HKOT23_BHH_finite_probability_integer_frequencies
-- name    : HKOT23.BHH.finite_probability_integer_frequencies
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:09:40.023313+00:00
-- url     : https://prove2.me/theorems/b2a2df56-70ac-5430-996d-b43785f0570c
-- title:
--   Integer frequencies approximate a finite probability vector
-- statement:
--   Let I be a nonempty finite set, w:I→ℝ nonnegative with sum one, and K a natural number. There are nonnegative integer counts c(i) summing exactly to K such that the sum over i of |K w(i)−c(i)| is at most 2|I|. In particular, powers of two can be used as the total number of equally likely bit seeds. This lemma concerns rounding a distribution only; it asserts no circuit bound.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_probability_integer_frequencies {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (K : ℕ) :
    ∃ counts : I → ℕ, (∑ i, counts i)=K ∧
      (∑ i, |(K:ℝ)*w i-(counts i:ℝ)|) ≤ 2*(Fintype.card I:ℝ) := by sorry
