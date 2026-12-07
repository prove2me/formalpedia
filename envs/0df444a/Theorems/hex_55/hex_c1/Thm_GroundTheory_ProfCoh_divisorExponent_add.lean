-- Prove2me | Theorems.hex_55.hex_c1.Thm_GroundTheory_ProfCoh_divisorExponent_add
-- name    : GroundTheory.ProfCoh.divisorExponent_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:53.132486+00:00
-- url     : https://prove2.me/theorems/55c1307c-162f-540d-b3f7-d73646790f86
-- title:
--   Prof Coh: divisor Exponent add
-- statement:
--   The Prof Coh construction uses the divisor Exponent add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L73-L77

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
omit [NumberField K]

theorem GroundTheory.ProfCoh.divisorExponent_add (D₁ D₂ : sDivisor S) (v : HeightOneSpectrum (𝓞 K)) :
    divisorExponent (D₁ + D₂) v = divisorExponent D₁ v + divisorExponent D₂ v := by sorry
