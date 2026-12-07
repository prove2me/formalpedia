-- Prove2me | Theorems.hex_c9.hex_55.Thm_GroundTheory_ProfCoh_sPresentation_surjective
-- name    : GroundTheory.ProfCoh.sPresentation_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:31.695915+00:00
-- url     : https://prove2.me/theorems/c9559a7b-be1b-5c34-b29c-b3cb653d6b43
-- title:
--   Prof Coh: s Presentation surjective
-- statement:
--   The Prof Coh construction uses the s Presentation surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L109-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L109-L127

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
variable (S)

theorem GroundTheory.ProfCoh.sPresentation_surjective [Finite S] : Surjective (sPresentation S) := by sorry
