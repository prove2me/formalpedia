-- Prove2me | Theorems.hex_b0.hex_8a.Thm_GroundTheory_Global_HeckeCharacter_tendsto_sub_mul_continuedLFunction_of_forall
-- name    : GroundTheory.Global.HeckeCharacter.tendsto_sub_mul_continuedLFunction_of_forall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:59.720421+00:00
-- url     : https://prove2.me/theorems/b08a5c82-3551-5405-91de-f3a7703092a6
-- title:
--   Hecke Character: tendsto sub mul continued LFunction of forall
-- statement:
--   The Hecke Character construction uses the tendsto sub mul continued LFunction of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/HeckeContinued.lean#L127-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/HeckeContinued.lean#L127-L148

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ

theorem GroundTheory.Global.HeckeCharacter.tendsto_sub_mul_continuedLFunction_of_forall :
    Tendsto (fun s ↦ (s - (1 - (τ : ℂ) * I)) * χ.continuedLFunction s) (𝓝[≠] (1 - (τ : ℂ) * I))
      (𝓝 ((χ.gammaFactor (1 - (τ : ℂ) * I))⁻¹ * (((normOneClassMeasure K univ).toReal : ℂ) *
        ((π : ℂ) ^ nrComplexPlaces K)⁻¹ * χ.fourierConst χ.conductorDifferentIdele))) := by sorry
