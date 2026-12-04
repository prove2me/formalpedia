-- Prove2me | Theorems.hex_7e.hex_96.Thm_GroundTheory_Global_HeckeCharacter_differentiable_const_mul_cpow_half
-- name    : GroundTheory.Global.HeckeCharacter.differentiable_const_mul_cpow_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:48.581147+00:00
-- url     : https://prove2.me/theorems/7e965b92-237a-5a17-8e44-14ff8399e90c
-- title:
--   Hecke Character: differentiable const mul cpow half
-- statement:
--   The Hecke Character construction uses the differentiable const mul cpow half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L35-L39

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.differentiable_const_mul_cpow_half {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) :
    DifferentiableAt ℂ (fun s ↦ ((π : ℂ) ^ nrComplexPlaces K)⁻¹ *
      (χ.discrNormConductor : ℂ) ^ (s / 2) * f s) s := by sorry
