-- Prove2me | Theorems.hex_ae.hex_92.Thm_P2M_UpperTheory_Reformulated_B_StabilizerIsOpen_stab_open__731451ce0ac0
-- name    : P2M_UpperTheory_Reformulated_B_StabilizerIsOpen_stab_open__731451ce0ac0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:15.844292+00:00
-- url     : https://prove2.me/theorems/ae925586-cf1a-5e45-ac26-564e0a78ddbe
-- title:
--   P2 M Upper Theory Reformulated B Stabilizer Is Open stab open  731451ce0ac0: P2 M Upper Theory Reformulated B Stabilizer Is Open stab open  731451ce0ac0
-- statement:
--   The P2 M Upper Theory Reformulated B Stabilizer Is Open stab open  731451ce0ac0 construction uses the P2 M Upper Theory Reformulated B Stabilizer Is Open stab open  731451ce0ac0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StabilizerIsOpen.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StabilizerIsOpen.lean#L3-L22

import Mathlib
import Definitions.hex_61.hex_94.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StabilizerIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_StabilizerIsOpen_stab_open__731451ce0ac0.{u_1, u_2} :
    ∀ {G : Type u_1} {V : Type u_2} [inst : Group G] [inst_1 : TopologicalSpace G] [IsTopologicalGroup G]
    [inst_3 : AddCommGroup V] [inst_4 : _root_.Module ℂ V] (ρ : Representation ℂ G V) (v : V),
    {k : G | ((ρ : G → V →ₗ[ℂ] V) k : V → V) v = v} ∈ nhds (1 : G) →
      IsOpen {k : G | ((ρ : G → V →ₗ[ℂ] V) k : V → V) v = v} := by sorry

alias «UpperTheory».«Reformulated».«B».«StabilizerIsOpen».«stab_open».«» := P2M_UpperTheory_Reformulated_B_StabilizerIsOpen_stab_open__731451ce0ac0
