-- Prove2me | Theorems.hex_b3.hex_5d.Thm_GlobalTheory_CompanionTheory_RSPlane_plane_measure_shell
-- name    : GlobalTheory.CompanionTheory.RSPlane.plane_measure_shell
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:56:54.950995+00:00
-- url     : https://prove2.me/theorems/b35d89f6-c00b-5b15-a36c-5165a1f49f60
-- title:
--   RSPlane: plane measure shell
-- statement:
--   The RSPlane construction uses the plane measure shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFifthOfSecond.lean#L66-L72

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.plane_measure_shell {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) (n : ℤ) :
    Ad3.R.m2 ψ (shell F n) = ((cc F * uu F n ^ 2 : ℝ≥0) : ℝ≥0∞) := by sorry
