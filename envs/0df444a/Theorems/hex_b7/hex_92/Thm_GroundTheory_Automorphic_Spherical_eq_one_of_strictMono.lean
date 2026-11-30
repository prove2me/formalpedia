-- Prove2me | Theorems.hex_b7.hex_92.Thm_GroundTheory_Automorphic_Spherical_eq_one_of_strictMono
-- name    : GroundTheory.Automorphic.Spherical.eq_one_of_strictMono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:32:54.212509+00:00
-- url     : https://prove2.me/theorems/b792ecb2-8460-5d53-8f20-20725a7c0c63
-- title:
--   Spherical: eq one of strict Mono
-- statement:
--   The Spherical construction uses the eq one of strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L179-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L179-L193

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.eq_one_of_strictMono {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) : τ = 1 := by sorry
