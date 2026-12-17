-- Prove2me | Theorems.hex_62.hex_4d.Thm_PrivPrivSPA_positive_gap_atom
-- name    : PrivPrivSPA.positive_gap_atom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:20:19.941145+00:00
-- url     : https://prove2.me/theorems/624d182b-fd51-5286-8b1e-fe7469c21899
-- title:
--   A symmetric family of noncommon atoms with positive surplus beyond the maximum
-- statement:
--   If a symmetric prior fails the common-or-single-positive condition, there are constants $m,L>0$ such that every bidder $k$ is submaximal on an atom $w$ with $$\Pr(w)=m,\qquad \sum_i w_i-\max_i w_i=L.$$
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix F, Proposition 4.2, pp. 40–43. Quantitative reformulation of the threshold deviation and symmetry arguments.

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory
open scoped ENNReal

theorem PrivPrivSPA.positive_gap_atom {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (h : ¬ P.CommonOrSinglePositive) :
    0 < P.vbar ∧ ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ ∀ k : Fin N, ∃ w : Fin N → ℝ,
      P.law.real {w} = m ∧ (∑ i, w i)-maxv w = L ∧ w k < maxv w := by sorry
