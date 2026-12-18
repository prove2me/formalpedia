-- Prove2me | Theorems.hex_b3.hex_c0.Thm_GlobalTheory_BigCell_sum_smul_blk
-- name    : GlobalTheory.BigCell.sum_smul_blk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:54:20.380581+00:00
-- url     : https://prove2.me/theorems/b3c0f0f2-9aba-54be-9936-6ae32a8f58d3
-- title:
--   Big Cell: sum smul blk
-- statement:
--   The Big Cell construction uses the sum smul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernHeight.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernHeight.lean#L94-L103

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_8b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingEverywhereOfRegularAlteration
import Definitions.hex_bf.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineSpaceCoveredSmoothOfRelativeDimensionAdd
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_2c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartBigCellStatement
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleBigCellMetricStatement
import Definitions.hex_bc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegrationDensitiesStatement
import Definitions.hex_a1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecompositionStatement
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctionalStatement
import Definitions.hex_46.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDiscriminantBigCellStatement
import Definitions.hex_3d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationMixedCoefficientStatement
import Definitions.hex_ae.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernHeight
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.BigCell
variable {ι : Type} [Fintype ι] {r : ι → ℕ}
omit [Fintype ι]

theorem GlobalTheory.BigCell.sum_smul_blk {n D : ℕ} (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) {α : Type} [Fintype α] (t : α → ℝ)
    (N : α → Matrix (Fin n) (Fin n) ℂ) (δ : α → (Σ a, Low (r a)) → ℝ) :
    ∑ x, (t x : ℂ) • blk ε (N x) (δ x) = blk ε (∑ x, (t x : ℂ) • N x) fun s => ∑ x, t x * δ x s := by sorry
