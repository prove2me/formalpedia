-- Prove2me | Theorems.hex_54.hex_df.Thm_HKOT23_BHH_martingale_scalar_bound
-- name    : HKOT23.BHH.martingale_scalar_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:58.007637+00:00
-- url     : https://prove2.me/theorems/54df52fe-0053-5921-9bcf-61a88d18af1a
-- title:
--   Scalar martingale estimate with bounded window overlap
-- statement:
--   Let $I$ be finite, let $a_i,b_i,c_i\in\mathbb R$, and let $\varepsilon,L\ge0$ satisfy $\varepsilon\sqrt L\le1$. Assume
--   $$a_i^2\le(b_i+\varepsilon c_i)a_i\quad(i\in I),\qquad \sum_i c_i^2\le L\sum_i a_i^2.$$
--
--   Then
--   $$(1-\varepsilon\sqrt L)^2\sum_i a_i^2\le\sum_i b_i^2.$$
--
--   This combines local estimates and the overlap multiplicity into the global quadratic lower bound used in the martingale gap proof.
-- source:
--   Local Lean source: `Solutions/HKOT23NachtergaeleScalar.lean`, lines 7–50 (module `Solutions.HKOT23NachtergaeleScalar`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.martingale_scalar_bound {I : Type*} [Fintype I]
    (a b c : I → ℝ) (eps L : ℝ) (heps : 0 ≤ eps) (hL : 0 ≤ L)
    (hsmall : eps*Real.sqrt L ≤ 1)
    (hlocal : ∀ i,(a i)^2 ≤ (b i+eps*c i)*a i)
    (hoverlap : (∑ i,(c i)^2) ≤ L*(∑ i,(a i)^2)) :
    (1-eps*Real.sqrt L)^2*(∑ i,(a i)^2) ≤ ∑ i,(b i)^2 := by sorry
