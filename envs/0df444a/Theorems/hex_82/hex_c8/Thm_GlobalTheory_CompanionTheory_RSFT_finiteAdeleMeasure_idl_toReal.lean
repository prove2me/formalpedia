-- Prove2me | Theorems.hex_82.hex_c8.Thm_GlobalTheory_CompanionTheory_RSFT_finiteAdeleMeasure_idl_toReal
-- name    : GlobalTheory.CompanionTheory.RSFT.finiteAdeleMeasure_idl_toReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:48.886601+00:00
-- url     : https://prove2.me/theorems/82c8d17f-f8fd-55ab-a9e0-5718c8353d41
-- title:
--   RSFT: finite Adele Measure idl to Real
-- statement:
--   The RSFT construction uses the finite Adele Measure idl to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeAbsNormUnitsPrimeIdealUnit.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeAbsNormUnitsPrimeIdealUnit.lean#L50-L59

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT

theorem GlobalTheory.CompanionTheory.RSFT.finiteAdeleMeasure_idl_toReal (S : Finset Pl) (N : S → ℤ) :
    (finiteAdeleMeasure ℚ (idealFiniteAdeles (idl S N))).toReal =
      ∏ v : S, (pOf v.1 : ℝ) ^ (-N v) := by sorry
