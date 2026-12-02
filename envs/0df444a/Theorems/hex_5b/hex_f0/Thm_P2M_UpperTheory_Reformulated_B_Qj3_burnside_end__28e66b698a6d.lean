-- Prove2me | Theorems.hex_5b.hex_f0.Thm_P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d
-- name    : P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:14.365158+00:00
-- url     : https://prove2.me/theorems/5bf0a040-453d-52fa-b1d4-f5cc699224ab
-- title:
--   P2 M Upper Theory Reformulated B Qj3 burnside end  28e66b698a6d: P2 M Upper Theory Reformulated B Qj3 burnside end  28e66b698a6d
-- statement:
--   The P2 M Upper Theory Reformulated B Qj3 burnside end  28e66b698a6d construction uses the P2 M Upper Theory Reformulated B Qj3 burnside end  28e66b698a6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BurnsideEnd.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BurnsideEnd.lean#L3-L31

import Mathlib
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BurnsideEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d.{u_3, u_4} :
    ∀ {K : Type u_3} {V : Type u_4} [inst : Field K] [IsAlgClosed K] [inst_2 : AddCommGroup V]
    [inst_3 : _root_.Module K V] [FiniteDimensional K V] (S : Subalgebra K (Module.End K V)),
    (∀ (N : Submodule K V), (∀ f ∈ S, ∀ v ∈ N, (f : V → V) v ∈ N) → N = ⊥ ∨ N = ⊤) → ∀ (f : Module.End K V), f ∈ S := by sorry

alias «UpperTheory».«Reformulated».«B».«Qj3».«burnside_end».«» := P2M_UpperTheory_Reformulated_B_Qj3_burnside_end__28e66b698a6d
