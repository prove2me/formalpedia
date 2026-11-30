-- Prove2me | Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
-- name    : GroundTheory.Automorphic.IsSubquotient.of_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:55:12.097901+00:00
-- url     : https://prove2.me/theorems/4a159622-9d49-5ff3-90ee-7420737b0a7d
-- title:
--   Is Subquotient: of surjective
-- statement:
--   The Is Subquotient construction uses the of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSubquotient.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSubquotient.lean#L53-L55

import Mathlib
import Definitions.hex_64.hex_f3.Def_GroundTheory_AutomorphicForms_FiniteLengthLattice
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable {π : Representation ℂ G W} {ρ : Representation ℂ G V} {θ : Representation ℂ G U}

theorem GroundTheory.Automorphic.IsSubquotient.of_surjective (q : Representation.IntertwiningMap ρ π) (hq : Surjective q) :
    IsSubquotient π ρ := by sorry
