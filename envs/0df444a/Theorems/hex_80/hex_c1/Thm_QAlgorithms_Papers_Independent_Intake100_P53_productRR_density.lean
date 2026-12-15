-- Prove2me | Theorems.hex_80.hex_c1.Thm_QAlgorithms_Papers_Independent_Intake100_P53_productRR_density
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.productRR_density
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:44:22.264006+00:00
-- url     : https://prove2.me/theorems/80c16ebf-2e51-5d26-8814-7bc20ab686ee
-- title:
--   Density-matrix property of the reverse-reconciliation conditional states
-- statement:
--   For every `BinaryProductModel` $M$ and each bit $j\in\{\mathrm{false},\mathrm{true}\}$,
--   the reverse-reconciliation conditional matrix `productRR M j` is a density matrix:
--   positive semidefinite with trace $1$. It is the convex mixture
--   $(1-e)\,\rho^{p,q}_{j,j} + e\,\rho^{p,q}_{\neg j,j}$ of tensor-product rank-one
--   dyads with $0\le e\le 1/2$.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII B, eqs. (50)--(53), p. 8: reverse-reconciliation conditional states, unitary equivalence, conditional spectrum/entropy and Holevo formula; Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.reverse_reconciliation.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

theorem productRR_density (M : BinaryProductModel) :
    ∀ j, QAlgorithms.IsDensityMatrix (productRR M j) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
