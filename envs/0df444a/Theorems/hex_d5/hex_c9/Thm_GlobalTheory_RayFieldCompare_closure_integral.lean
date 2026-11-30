-- Prove2me | Theorems.hex_d5.hex_c9.Thm_GlobalTheory_RayFieldCompare_closure_integral
-- name    : GlobalTheory.RayFieldCompare.closure_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:41.954601+00:00
-- url     : https://prove2.me/theorems/d5c91ff7-51e9-5c1d-bf00-88323fb3459a
-- title:
--   Ray Field Compare: closure integral
-- statement:
--   The Ray Field Compare construction uses the closure integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L109-L116

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayFieldCompare.closure_integral (𝔪 : Ideal (𝓞 K)) :
    Subgroup.closure (integral 𝔪 : Set (idealsPrimeTo 𝔪)) = ⊤ := by sorry
