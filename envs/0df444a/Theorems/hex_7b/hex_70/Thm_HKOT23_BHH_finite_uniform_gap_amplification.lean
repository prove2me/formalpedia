-- Prove2me | Theorems.hex_7b.hex_70.Thm_HKOT23_BHH_finite_uniform_gap_amplification
-- name    : HKOT23.BHH.finite_uniform_gap_amplification
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:41.817511+00:00
-- url     : https://prove2.me/theorems/7b70183c-6ac7-5cd2-8f20-3e4d7d0f26f2
-- title:
--   Finite rounding preserves half a known expander gap
-- statement:
--   Let finitely many contractions T(i) in a real normed algebra fix the same idempotent P on both sides. Assume a probability-weighted average is within 1−g of P, where g>0. For any positive integer K satisfying K g≥4|I|, there is a uniform K-seed average F within 1−g/2 of P. Powers F^(n+1) have error at most ε whenever ε>0 and log(1/ε)≤(n+1)g/2. The initial gap is an explicit hypothesis; the theorem concerns rounding and amplification only.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Mathlib
import Theorems.hex_a0.hex_82.Thm_HKOT23_BHH_finite_uniform_average_approximation
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.finite_uniform_gap_amplification {I R : Type*} [Fintype I] [Nonempty I]
    [NormedRing R] [NormedAlgebra ℝ R]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (T : I → R) (hT : ∀ i, ‖T i‖ ≤ 1) (P : R)
    (hTP : ∀ i, T i*P=P) (hPT : ∀ i, P*T i=P) (hPP : P*P=P)
    (gap : ℝ) (hgap : 0 < gap) (hmodel : ‖(∑ i, w i • T i)-P‖ ≤ 1-gap)
    (K : ℕ) (hK : 0 < K) (hbudget : 4*(Fintype.card I:ℝ) ≤ (K:ℝ)*gap) :
    ∃ sample : Fin K → I,
      let F := (1/(K:ℝ)) • ∑ r : Fin K, T (sample r)
      ‖F-P‖ ≤ 1-gap/2 ∧
      ∀ eps : ℝ, 0 < eps → ∀ n : ℕ,
        Real.log (1/eps) ≤ ((n+1:ℕ):ℝ)*(gap/2) → ‖F^(n+1)-P‖ ≤ eps := by sorry
