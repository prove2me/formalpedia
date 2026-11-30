-- Prove2me | Theorems.hex_96.hex_c2.Thm_FoundationsML_MultiClass_rademacher_equal_coefficient_khintchine_lower_bound
-- name    : FoundationsML.MultiClass.rademacher_equal_coefficient_khintchine_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:26:23.136125+00:00
-- url     : https://prove2.me/theorems/96c2715a-10be-5020-9af2-523efcb5005a
-- title:
--   Khintchine lower bound with equal coefficients: $\mathbb E|\varepsilon_1+\dots+\varepsilon_m|\ge\sqrt{m/2}$
-- statement:
--   This is the equal-coefficient case of the sharp lower Khintchine–Kahane inequality (inequality (A.2) in Lemma A.1 of Lei, Dogan, Zhou and Kloft), for the absolute value of a simple random walk.
--
--   Let $m\ge0$ and let $\varepsilon_1,\dots,\varepsilon_m$ be independent Rademacher variables, i.e. uniformly distributed on $\{-1,+1\}$. Then
--   $$
--   \mathbb E\,\Big|\sum_{k=1}^m\varepsilon_k\Big|\ \ge\ \sqrt{\frac m2}.
--   $$
--   The constant $1/\sqrt2$ is optimal: for $m=2$, $\mathbb E|\varepsilon_1+\varepsilon_2|=1=\sqrt{2/2}$.
--
--   This is the form of (A.2) used for the lower bounds on worst-case Rademacher complexities in Proposition 7 of the paper: when all vectors in a Rademacher series coincide, $\mathbb E\|\sum_i\varepsilon_iv\|=\|v\|\,\mathbb E|\sum_i\varepsilon_i|$.
--
--   **Formalization Note** The expectation is the average over all $2^m$ sign patterns $\varepsilon\in\{\mathrm{true},\mathrm{false}\}^m$ (`Fin m → Bool`), with $\mathrm{true}\mapsto1$ and $\mathrm{false}\mapsto-1$.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Appendix A, Lemma A.1 (a), inequality (A.2), p. 37 (special case v_1 = ... = v_m = 1 in H = R, as used in the proof of Proposition 7, Section 6.3, p. 32)

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem rademacher_equal_coefficient_khintchine_lower_bound (m : ℕ) :
    Real.sqrt (m / 2) ≤
      (∑ ε : Fin m → Bool, |∑ k, (if ε k then (1 : ℝ) else -1)|) / 2 ^ m := by sorry

end FoundationsML.MultiClass
