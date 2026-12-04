-- Prove2me | Theorems.hex_bd.hex_fe.Thm_GroundTheory_Global_HeckeCharacter_differentiable_const_cpow_mul
-- name    : GroundTheory.Global.HeckeCharacter.differentiable_const_cpow_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:27.687516+00:00
-- url     : https://prove2.me/theorems/bdfef36c-a28e-5916-b676-5aebca371ad2
-- title:
--   Hecke Character: differentiable const cpow mul
-- statement:
--   The Hecke Character construction uses the differentiable const cpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremScaling.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremScaling.lean#L121-L124

import Mathlib
import Definitions.hex_e1.hex_a3.Def_GroundTheory_GlobalFields_TateThesis_TateMainUnique
import Definitions.hex_27.hex_78.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourier
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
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
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.differentiable_const_cpow_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) {r : ℝ}
    (hr : 0 < r) : Differentiable ℂ fun s ↦ c * (r : ℂ) ^ s * f s := by sorry
