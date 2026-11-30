-- Prove2me | Theorems.hex_66.hex_7c.Thm_UpperTheory_Reformulated_B_Qi36_aux
-- name    : UpperTheory.Reformulated.B.Qi36.aux
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:16:32.678579+00:00
-- url     : https://prove2.me/theorems/667cafbb-8d9b-4c6d-bd40-86854dc5fd30
-- title:
--   Qi36: aux
-- statement:
--   The Qi36 construction uses the aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreSide.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreSide.lean#L3-L31

import Mathlib
import Definitions.hex_84.hex_86.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi36.aux :
    ∀ {R Q M : Type} [inst : CommRing R] [inst_1 : Group Q]
    [inst_2 : AddCommGroup M] [inst_3 : _root_.Module R M] (π : Representation R Q M) (H : Subgroup Q) (f : Q → M),
    (∀ (g h : Q), f (g * h) = f g + ((π : Q → M →ₗ[R] M) g : M → M) (f h)) →
      (∀ u ∈ H, f u = (0 : M)) → ∃ (m : M), ∀ (g : Q), H.index • f g = ((π : Q → M →ₗ[R] M) g : M → M) m - m := by sorry
