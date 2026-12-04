-- Prove2me | Theorems.hex_5c.hex_19.Thm_GroundTheory_Automorphic_CuspidalSpectrum_sum_altSign_rconv_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.sum_altSign_rconv_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:43:05.731037+00:00
-- url     : https://prove2.me/theorems/5c19f7a2-ae6a-524f-a35d-4d94c21d4a55
-- title:
--   Cuspidal Spectrum: sum alt Sign rconv eq
-- statement:
--   The Cuspidal Spectrum construction uses the sum alt Sign rconv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/RconvDiff.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/RconvDiff.lean#L38-L52

import Mathlib
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Definitions.hex_f1.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusReduction
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.sum_altSign_rconv_eq (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (x : normOneGL K n) {k : ℕ}
    (C : (Fin k → Bool) → ArchUnits K n) :
    ∑ ε, (altSign ε : ℂ) * rconv Γ₁ μ f φ (x * archProj K n (C ε)) =
      rconv Γ₁ μ (fun w => ∑ ε, (altSign ε : ℂ) * f ((archProj K n (C ε))⁻¹ * w)) φ x := by sorry
