-- Prove2me | Theorems.hex_a1.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_mean_log_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.mean_log_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:52:35.778033+00:00
-- url     : https://prove2.me/theorems/a187f344-8b63-5da3-9c12-6394cf8cb217
-- title:
--   Key Deg: mean log nonneg
-- statement:
--   The Key Deg construction uses the mean log nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreeOfBadReduction.lean#L59-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreeOfBadReduction.lean#L59-L81

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExactKeyFormulaProofStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_45.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugate
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_1c.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonvanishingSectionFieldExtStatement
import Definitions.hex_fa.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyInputFromPpDataStatement
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyOverLieBasisDegreeStatement
import Definitions.hex_01.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreePpDataStatement
import Definitions.hex_22.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeMetricFrameInnerStatement
import Definitions.hex_fe.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannFormStatement
import Definitions.hex_42.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedDegreeGramDetStatement
import Definitions.hex_69.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreeOfBadReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg

theorem GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.mean_log_nonneg {L : Type} [Field L] [NumberField L] (k : L) (hk : k ≠ 0) (hint : IsIntegral ℤ k) :
    0 ≤ mean L (fun σ => Real.log ‖σ k‖) := by sorry
