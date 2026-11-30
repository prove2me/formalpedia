-- Prove2me | Theorems.hex_c7.hex_ec.Thm_GroundTheory_Automorphic_ArchWhittaker_fourier_neg_coe_eq_chi
-- name    : GroundTheory.Automorphic.ArchWhittaker.fourier_neg_coe_eq_chi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:43.470477+00:00
-- url     : https://prove2.me/theorems/c7ec6c45-95ac-4c3a-8f9d-f975084a1379
-- title:
--   Arch Whittaker: fourier neg coe eq chi
-- statement:
--   The Arch Whittaker construction uses the fourier neg coe eq chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L248-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L248-L253

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.fourier_neg_coe_eq_chi (n : ℤ) (θ : ℝ) :
    fourier (-n) (θ : AddCircle (2 * π - 0)) = chi n (-θ) := by sorry
