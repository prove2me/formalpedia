-- Prove2me | Theorems.hex_51.hex_86.Thm_GEPPGrowth_Main_proposition_3_3_general
-- name    : GEPPGrowth.Main.proposition_3_3_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:21:19.713502+00:00
-- url     : https://prove2.me/theorems/51865426-792c-5215-9236-7400949dfcb2
-- title:
--   Proposition 3.3 without positive semidefiniteness — Compression preserves the relevant spectral norm
-- statement:
--   This is a variant of Proposition 3.3 of the paper in which the matrix $\Sigma^{(k)}$ is an arbitrary real square matrix, not necessarily positive semidefinite. It was noted by domodus, who proved the original statement, that positive semidefiniteness is not used.
--
--   Let $S$ be any real $(d+1)\times(d+1)$ matrix, let $y\ne0$ be a vector in $\mathbb R^{d+1}$, let $i$ be a coordinate with $|y[i]|=\max_j|y[j]|$, and let $r=y/y[i]$. Write $\Sigma^{+}=\Pi_1P_{1,i}(I-re_i^\top)S(I-e_ir^\top)P_{1,i}^\top\Pi_1^\top$ for the updated matrix of §3. Both norms below are induced Euclidean operator norms. Then
--
--   $$
--   \|\Sigma^{+}\|_2=\|(I-re_i^\top)\,S\,(I-e_ir^\top)\|_2 .
--   $$
--
--   The paper's Proposition 3.3 is the case of a positive semidefinite $S=\Sigma^{(k)}$; it identifies the operator norm retained by the actual update.
--
--   Differences from the source:
--   - encoding: 1-based finite matrix and vector coordinates → zero-based Fin coordinates and explicitly translated dimensions; reason: a relabeling of every source instance; all arithmetic exponents remain real
--   - encoding: the defined ratio r=y/y[i] in the actual update → explicit nonzero residual column; reason: states the source defined-input domain; the excluded zero column is null for every positive definite process covariance
--   - encoding: any maximizing pivot coordinate, including ties → a free pivot coordinate with the explicit absolute-maximizer predicate; reason: retains the deterministic source claims on tied vectors as well as the concrete algorithm convention
--   - strengthening: the hypothesis that the covariance is positive semidefinite is dropped; reason: the published proof of the original statement does not use it
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), Proposition 3.3, printed p.7, PDF p.8 (variant without the PSD hypothesis)

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Proposition 3.3, printed p.7 / PDF p.8. Every maximizing pivot coordinate, including ties; actual update with zero pivot row and column. Variant without the hypothesis that `S` is positive semidefinite. -/
theorem proposition_3_3_general (d : ℕ) (S : Mat (d+1))
    (y : Vec (d+1)) (hy : y ≠ 0) (i : Fin (d+1)) (hi : IsMaxPivot y i) :
    GaussianMatrix.specNorm (updateAt S y i) =
      GaussianMatrix.specNorm (eliminationAt y i * S * (eliminationAt y i).transpose) := by sorry

end GEPPGrowth.Main
