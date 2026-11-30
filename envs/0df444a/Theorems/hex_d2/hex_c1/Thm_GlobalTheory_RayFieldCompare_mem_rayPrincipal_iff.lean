-- Prove2me | Theorems.hex_d2.hex_c1.Thm_GlobalTheory_RayFieldCompare_mem_rayPrincipal_iff
-- name    : GlobalTheory.RayFieldCompare.mem_rayPrincipal_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:44.419204+00:00
-- url     : https://prove2.me/theorems/d2c10c7e-828f-596b-834f-6f61f0b876b1
-- title:
--   Ray Field Compare: mem ray Principal iff
-- statement:
--   The Ray Field Compare construction uses the mem ray Principal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L127-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L127-L153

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

theorem GlobalTheory.RayFieldCompare.mem_rayPrincipal_iff (𝔪 I : Ideal (𝓞 K)) (J : idealsPrimeTo 𝔪)
    (hJ : (J.1 : FractionalIdeal (𝓞 K)⁰ K) = I) :
    J ∈ (rayPrincipal 𝔪).subgroupOf (idealsPrimeTo 𝔪) ↔
      ∃ α β : 𝓞 K, RayPair 𝔪 α β ∧ I * Ideal.span {β} = Ideal.span {α} := by sorry
