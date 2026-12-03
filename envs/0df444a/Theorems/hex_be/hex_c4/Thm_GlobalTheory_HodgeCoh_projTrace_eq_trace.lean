-- Prove2me | Theorems.hex_be.hex_c4.Thm_GlobalTheory_HodgeCoh_projTrace_eq_trace
-- name    : GlobalTheory.HodgeCoh.projTrace_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:09.911747+00:00
-- url     : https://prove2.me/theorems/bec49854-2f7d-5ccb-ac19-0f0f3859dbf8
-- title:
--   Hodge Coh: proj Trace eq trace
-- statement:
--   The Hodge Coh construction uses the proj Trace eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L32-L35

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {R M}

theorem GlobalTheory.HodgeCoh.projTrace_eq_trace [Module.Free R M] (φ : Module.End R M) :
    projTrace R M φ = LinearMap.trace R M φ := by sorry
