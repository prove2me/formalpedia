-- Prove2me | Theorems.hex_a5.hex_f5.Thm_GlobalTheory_CompanionTheory_ThetaSpan_re_hh_expand
-- name    : GlobalTheory.CompanionTheory.ThetaSpan.re_hh_expand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:31:39.221146+00:00
-- url     : https://prove2.me/theorems/a5f52e72-56f4-570a-8ff3-62e6c54dac17
-- title:
--   Theta Span: re hh expand
-- statement:
--   The Theta Span construction uses the re hh expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L339-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L339-L349

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.CompanionTheory.ThetaSpan.re_hh_expand (hH : Hm.IsHermitian) (r w : Fin g → ℂ) (t : ℕ) :
    (hh Hm (r + (t : ℂ) • w) (r + (t : ℂ) • w)).re =
      (hh Hm r r).re + 2 * t * (hh Hm w r).re + (t : ℝ) ^ 2 * (hh Hm w w).re := by sorry
