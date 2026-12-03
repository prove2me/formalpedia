-- Prove2me | Theorems.hex_87.hex_05.Thm_GlobalTheory_HodgeCoh_projTrace_smulRight
-- name    : GlobalTheory.HodgeCoh.projTrace_smulRight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:10.612277+00:00
-- url     : https://prove2.me/theorems/870548b0-dfd0-5b85-b620-7ef2282ede8f
-- title:
--   Hodge Coh: proj Trace smul Right
-- statement:
--   The Hodge Coh construction uses the proj Trace smul Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L27-L30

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

theorem GlobalTheory.HodgeCoh.projTrace_smulRight (ξ : Module.Dual R M) (m : M) :
    projTrace R M (ξ.smulRight m) = ξ m := by sorry
