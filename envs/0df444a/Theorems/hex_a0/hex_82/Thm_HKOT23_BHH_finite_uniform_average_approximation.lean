-- Prove2me | Theorems.hex_a0.hex_82.Thm_HKOT23_BHH_finite_uniform_average_approximation
-- name    : HKOT23.BHH.finite_uniform_average_approximation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:12:00.254134+00:00
-- url     : https://prove2.me/theorems/a082c2ee-e3af-52d2-82d0-f49720a5188e
-- title:
--   Uniform finite seeds approximate a weighted contraction average
-- statement:
--   Let I be a nonempty finite set with probability weights w, and let T(i) be vectors of norm at most one in a real normed space. For every positive integer K there is a deterministic map from K equally likely seeds into I for which the resulting uniform average differs from the weighted average by at most 2|I|/K. The proof realizes rounded integer frequencies by a finite sampler. No spectral gap or efficient selector circuit is assumed or concluded.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Mathlib
import Theorems.hex_b2.hex_a2.Thm_HKOT23_BHH_finite_probability_integer_frequencies
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_uniform_average_approximation {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → E) (hT : ∀ i, ‖T i‖ ≤ 1) (K : ℕ) (hK : 0 < K) :
    ∃ sample : Fin K → I,
      ‖(1/(K:ℝ)) • (∑ r : Fin K, T (sample r))-∑ i, w i • T i‖ ≤
        2*(Fintype.card I:ℝ)/(K:ℝ) := by sorry
