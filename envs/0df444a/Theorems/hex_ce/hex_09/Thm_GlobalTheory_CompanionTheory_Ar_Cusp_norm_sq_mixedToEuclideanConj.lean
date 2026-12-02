-- Prove2me | Theorems.hex_ce.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_norm_sq_mixedToEuclideanConj
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.norm_sq_mixedToEuclideanConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:08.323269+00:00
-- url     : https://prove2.me/theorems/ce090662-d606-5fcb-b962-6b38e9d34030
-- title:
--   Cusp: norm sq mixed To Euclidean Conj
-- statement:
--   The Cusp construction uses the norm sq mixed To Euclidean Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmFieldSmallIntegralBasis.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CmFieldSmallIntegralBasis.lean#L60-L68

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_76.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIndependentLeOfDualMin
import Definitions.hex_74.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField.InfinitePlace NumberField.mixedEmbedding Module GroundTheory.Global
open scoped ComplexConjugate nonZeroDivisors Classical
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.norm_sq_mixedToEuclideanConj (x : mixedSpace K) :
    ‖mixedToEuclideanConj K x‖ ^ 2 = ∑ w, x.1 w ^ 2 + ∑ w, 2 * ‖x.2 w‖ ^ 2 := by sorry
