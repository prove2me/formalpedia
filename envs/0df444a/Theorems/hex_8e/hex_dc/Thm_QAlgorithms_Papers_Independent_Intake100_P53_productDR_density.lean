-- Prove2me | Theorems.hex_8e.hex_dc.Thm_QAlgorithms_Papers_Independent_Intake100_P53_productDR_density
-- name    : QAlgorithms.Papers.Independent.Intake100.P53.productDR_density
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:36:42.688154+00:00
-- url     : https://prove2.me/theorems/8edcee38-b369-5309-a2e5-4e873507d704
-- title:
--   Density-matrix property of the direct-reconciliation conditional states
-- statement:
--   For every `BinaryProductModel` $M$ and each bit $i\in\{\mathrm{false},\mathrm{true}\}$,
--   the direct-reconciliation conditional matrix `productDR M i` is a density matrix:
--   positive semidefinite with trace $1$. Each `productDR M i` is the convex mixture
--   $(1-e)\,\rho^{p,q}_{i,i} + e\,\rho^{p,q}_{i,\neg i}$ of tensor-product rank-one
--   dyads, with $0\le e\le 1/2$.
-- source:
--   Heid--Luetkenhaus, arXiv:quant-ph/0608015v4, section VII A, eqs. (45)--(49), pp. 7--8: direct-reconciliation conditional density matrices, unitary equivalence, conditional spectrum/entropy and Holevo formula; Prove2Me milestone QAlgorithms.Papers.Independent.Intake100.P53.direct_reconciliation.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

theorem productDR_density (M : BinaryProductModel) :
    ∀ i, QAlgorithms.IsDensityMatrix (productDR M i) := by
  sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end
