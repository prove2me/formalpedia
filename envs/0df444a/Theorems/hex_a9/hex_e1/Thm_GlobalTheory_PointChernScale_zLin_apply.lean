-- Prove2me | Theorems.hex_a9.hex_e1.Thm_GlobalTheory_PointChernScale_zLin_apply
-- name    : GlobalTheory.PointChernScale.zLin_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:32:28.73207+00:00
-- url     : https://prove2.me/theorems/a9e1d3d4-e724-59c9-b7de-241d01bc1aa7
-- title:
--   Point Chern Scale: z Lin apply
-- statement:
--   The Point Chern Scale construction uses the z Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityBoundedDomainModelEqMulOrigin.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityBoundedDomainModelEqMulOrigin.lean#L56-L57

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Definitions.hex_57.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureModelGramConjMulTransposeInvStatement
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureModelGramConjugateEmbeddingStatement
import Definitions.hex_2d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefEqConjTransposeMulSelfOfIsUnitDetStatement
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefOneSubMulConjTransposeOfPosDefSwapStatement
import Definitions.hex_ec.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyConjLinearSubstCurvatureStatement
import Definitions.hex_0c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernFormPolyCoeffReindexFrameStatement
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainModelEqMulOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.PointChernScale
open Matrix
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.PointChernScale.zLin_apply {H : Host E} {Dw : Datum H} {n : ℕ} (ix : Fin n ≃ GlobalTheory.AllWt.Psi H × Fin Dw.p × Fin Dw.q)
    (σ : GlobalTheory.AllWt.Psi H) (u : ReciprocityTheory.L2DbarEstimates.V n) : zLin ix σ u = coordOf ix u σ := by sorry
