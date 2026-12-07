-- Prove2me | Theorems.hex_ba.hex_02.Thm_GroundTheory_ProfCoh_finiteProj_divisorIdele
-- name    : GroundTheory.ProfCoh.finiteProj_divisorIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:50.756307+00:00
-- url     : https://prove2.me/theorems/ba027296-fb42-5520-b1d1-8e96bd46d88c
-- title:
--   Prof Coh: finite Proj divisor Idele
-- statement:
--   The Prof Coh construction uses the finite Proj divisor Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L79-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L79-L96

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

theorem GroundTheory.ProfCoh.finiteProj_divisorIdele (D : sDivisor S) (v : HeightOneSpectrum (𝓞 K)) :
    finiteProj v (Additive.toMul (divisorIdele S D)) = localUniformizer v ^ divisorExponent D v := by sorry
