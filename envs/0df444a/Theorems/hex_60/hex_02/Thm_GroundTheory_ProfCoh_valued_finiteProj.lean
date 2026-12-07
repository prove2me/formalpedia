-- Prove2me | Theorems.hex_60.hex_02.Thm_GroundTheory_ProfCoh_valued_finiteProj
-- name    : GroundTheory.ProfCoh.valued_finiteProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:32.638191+00:00
-- url     : https://prove2.me/theorems/6002d7e2-ba00-599f-8bc1-db238c70a5f1
-- title:
--   Prof Coh: valued finite Proj
-- statement:
--   The Prof Coh construction uses the valued finite Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L13-L15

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

theorem GroundTheory.ProfCoh.valued_finiteProj (v : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup K) :
    Valued.v ((finiteProj v x : (v.adicCompletion K)ˣ) : v.adicCompletion K) = WithZero.exp (-ord v x) := by sorry
