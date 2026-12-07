-- Prove2me | Theorems.hex_c4.hex_71.Thm_GlobalTheory_CompanionTheory_GL2Factorization_OrthParam_rot_orth
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.OrthParam.rot_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:27.058668+00:00
-- url     : https://prove2.me/theorems/c4715592-e0bb-5fe5-94c5-085401ada42f
-- title:
--   Orth Param: rot orth
-- statement:
--   The Orth Param construction uses the rot orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRealRotationOrthogonal.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRealRotationOrthogonal.lean#L53-L58

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_1d.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealRotationOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.OrthParam

theorem GlobalTheory.CompanionTheory.GL2Factorization.OrthParam.rot_orth (θ : ℝ) : (GL2LocalData.rotR θ).val * (GL2LocalData.rotR θ).valᵀ = 1 := by sorry
