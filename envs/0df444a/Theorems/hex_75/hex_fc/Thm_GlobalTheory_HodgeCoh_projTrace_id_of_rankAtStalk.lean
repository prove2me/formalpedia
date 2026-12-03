-- Prove2me | Theorems.hex_75.hex_fc.Thm_GlobalTheory_HodgeCoh_projTrace_id_of_rankAtStalk
-- name    : GlobalTheory.HodgeCoh.projTrace_id_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:09.752611+00:00
-- url     : https://prove2.me/theorems/75fcdacc-d7ec-5a72-8e37-aac809038ec1
-- title:
--   Hodge Coh: proj Trace id of rank At Stalk
-- statement:
--   The Hodge Coh construction uses the proj Trace id of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L59-L70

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

theorem GlobalTheory.HodgeCoh.projTrace_id_of_rankAtStalk {d : ℕ} (h : ∀ p, Module.rankAtStalk (R := R) M p = d) :
    projTrace R M LinearMap.id = d := by sorry
