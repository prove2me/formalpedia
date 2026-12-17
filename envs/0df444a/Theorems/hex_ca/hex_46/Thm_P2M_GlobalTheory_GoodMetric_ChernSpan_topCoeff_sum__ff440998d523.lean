-- Prove2me | Theorems.hex_ca.hex_46.Thm_P2M_GlobalTheory_GoodMetric_ChernSpan_topCoeff_sum__ff440998d523
-- name    : P2M_GlobalTheory_GoodMetric_ChernSpan_topCoeff_sum__ff440998d523
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:20:17.940249+00:00
-- url     : https://prove2.me/theorems/ca4696a1-9e4d-5380-81b0-bbbc34e7713e
-- title:
--   P2 M Global Theory Good Metric Chern Span top Coeff sum  ff440998d523: P2 M Global Theory Good Metric Chern Span top Coeff sum  ff440998d523
-- statement:
--   The P2 M Global Theory Good Metric Chern Span top Coeff sum  ff440998d523 construction uses the P2 M Global Theory Good Metric Chern Span top Coeff sum  ff440998d523 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffChernPolyEqSumRepresentations.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffChernPolyEqSumRepresentations.lean#L20-L23

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_db.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityEqZeroOfWeightedDegreeNeDim
import Definitions.hex_7c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalWeightedHomogeneousChernMemChernCoefficientStatement
import Definitions.hex_dc.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffChernPolyEqSumRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
  GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan

theorem P2M_GlobalTheory_GoodMetric_ChernSpan_topCoeff_sum__ff440998d523 {n : ℕ} {κ : Type} (s : Finset κ) (P : κ → MvPolynomial (Fin n × Fin n) ℂ) :
    topCoeff (∑ i ∈ s, P i) = ∑ i ∈ s, topCoeff (P i) := by sorry

alias «GlobalTheory».«GoodMetric».«ChernSpan».«topCoeff_sum'» := P2M_GlobalTheory_GoodMetric_ChernSpan_topCoeff_sum__ff440998d523
