-- Prove2me | Theorems.hex_cf.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_LineProof_len_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.LineProof.len_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:09.342898+00:00
-- url     : https://prove2.me/theorems/cff7b0f0-1d43-576d-b18e-ecca7d01beea
-- title:
--   Line Proof: len pos
-- statement:
--   The Line Proof construction uses the len pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineOfKeyDegree.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineOfKeyDegree.lean#L181-L194

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaSectionsBoundedStatement
import Definitions.hex_ae.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IteratedDerivBoundGaussianGrowthStatement
import Definitions.hex_9a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterionStatement
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_bc.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtensionStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_43.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralJetBasisStatement
import Definitions.hex_fe.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBoundStatement
import Definitions.hex_ef.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMeanStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_b8.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineOfKeyDegree
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.LineProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.Sl.LineProof.len_pos {H : Host E} {L : Type} [Field L] [NumberField L] (D : PPData H L) (x : D.B.carrier) (hx : x ≠ 0)
    (σ : L →+* ℂ) : 0 < D.len σ x := by sorry
