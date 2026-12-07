-- Prove2me | Theorems.hex_a6.hex_ae.Thm_GroundTheory_ProfCoh_valued_localUniformizer_zpow
-- name    : GroundTheory.ProfCoh.valued_localUniformizer_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:51.987835+00:00
-- url     : https://prove2.me/theorems/a6ae4a4b-421d-5f33-8be5-f9e1cecfb113
-- title:
--   Prof Coh: valued local Uniformizer zpow
-- statement:
--   The Prof Coh construction uses the valued local Uniformizer zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L24-L28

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

theorem GroundTheory.ProfCoh.valued_localUniformizer_zpow (v : HeightOneSpectrum (𝓞 K)) (k : ℤ) :
    Valued.v (((localUniformizer v ^ k : (v.adicCompletion K)ˣ)) : v.adicCompletion K) =
      WithZero.exp (-k) := by sorry
