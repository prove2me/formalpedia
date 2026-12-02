-- Prove2me | Theorems.hex_61.hex_ab.Thm_HKOT23_BHH_polynomial_coefficient_mem_eval_span
-- name    : HKOT23.BHH.polynomial_coefficient_mem_eval_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:18.865723+00:00
-- url     : https://prove2.me/theorems/61abf32f-3ef4-5d3f-a899-f8428999c61b
-- title:
--   Polynomial coefficient vectors lie in the evaluation span
-- statement:
--   Let $I$ be finite, let $\Sigma$ be any variable index set, and let $p_i\in\mathbb C[X_s:s\in\Sigma]$ for $i\in I$. For every finitely supported exponent function $a:\Sigma\to\mathbb N$, the vector of coefficients of the monomial $X^a$ satisfies
--   $$(\operatorname{coeff}_a p_i)_{i\in I}\in\operatorname{span}_{\mathbb C}\{(p_i(x))_{i\in I}:x\in\mathbb C^\Sigma\}.$$
--
--   This recovers tensor coefficient vectors from evaluations in the symmetric tensor span argument.
-- source:
--   Local Lean source: `Solutions/HKOT23PolynomialCoefficientSpan.lean`, lines 7–33 (module `Solutions.HKOT23PolynomialCoefficientSpan`). Local Schur–Weyl, invariant-subspace, or Haar-moment support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and the permutation-ground-space framework of BHH16 (https://arxiv.org/pdf/1208.0692v4).

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.polynomial_coefficient_mem_eval_span {I σ : Type*} [Fintype I]
    (p : I → MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (fun i => MvPolynomial.coeff d (p i)) ∈
      Submodule.span ℂ (Set.range (fun x : σ → ℂ => fun i => MvPolynomial.eval x (p i))) := by sorry
