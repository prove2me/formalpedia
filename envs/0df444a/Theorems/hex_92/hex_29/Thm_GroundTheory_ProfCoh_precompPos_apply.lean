-- Prove2me | Theorems.hex_92.hex_29.Thm_GroundTheory_ProfCoh_precompPos_apply
-- name    : GroundTheory.ProfCoh.precompPos_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:58.694834+00:00
-- url     : https://prove2.me/theorems/9229d2fa-a557-5346-9032-09a9bfb1bdc5
-- title:
--   Prof Coh: precomp Pos apply
-- statement:
--   The Prof Coh construction uses the precomp Pos apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L47-L49

import Mathlib
import Definitions.hex_b3.hex_49.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGS
import Definitions.hex_fd.hex_c4.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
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
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField Function
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ)

theorem GroundTheory.ProfCoh.precompPos_apply (f : SIdeleClassGroup S →* Multiplicative (ZMod n)) (x : IdeleGroup K) :
    precompPos S n f (SIdeleClassGroupPos.mk S x) = f (SIdeleClassGroup.mk S x) := by sorry
