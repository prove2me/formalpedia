-- Prove2me | Theorems.hex_c0.hex_ef.Thm_HKOT23_BHH_martingale_localization_of_commutation
-- name    : HKOT23.BHH.martingale_localization_of_commutation
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:37.464143+00:00
-- url     : https://prove2.me/theorems/c0efef36-ef35-56bc-aa6c-f84fde23d338
-- title:
--   Commutation localizes a martingale pairing to its window
-- statement:
--   Let $I$ be finite, $E$ a complex Hilbert space, and $A_i:E\to E$ bounded self-adjoint operators with $A_iA_j=0$ for $i\ne j$. Suppose $x=\sum_jA_jx$. Let $Q_i$ be bounded linear operators and $W_i\subseteq I$ finite windows with $i\in W_i$. Assume $A_jQ_i=Q_iA_j$ whenever $j\notin W_i$. For every $i\in I$,
--   $$\langle x,Q_iA_ix\rangle=\left\langle\sum_{j\in W_i}A_jx,Q_iA_ix\right\rangle.$$
--
--   This removes contributions outside the interaction window in the martingale gap proof.
-- source:
--   Local proved source: [Solutions/HKOT23NachtergaeleLocalization.lean, lines 7–40](/home/krivi/internship/lean/Solutions/HKOT23NachtergaeleLocalization.lean:7) (source module Solutions.HKOT23NachtergaeleLocalization). Local commutation-localization step in the Nachtergaele martingale argument; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.martingale_localization_of_commutation {I E : Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : I → E →L[ℂ] E) (hA : ∀ i,IsSelfAdjoint (A i))
    (horth : ∀ i j,i ≠ j → A i*A j=0)
    (x : E) (hx : x=∑ j,A j x) (Q : I → E →L[ℂ] E)
    (window : I → Finset I) (hself : ∀ i,i ∈ window i)
    (hcomm : ∀ i j,j ∉ window i → A j*Q i=Q i*A j) (i : I) :
    inner ℂ x (Q i (A i x))=
      inner ℂ (∑ j ∈ window i,A j x) (Q i (A i x)) := by sorry
