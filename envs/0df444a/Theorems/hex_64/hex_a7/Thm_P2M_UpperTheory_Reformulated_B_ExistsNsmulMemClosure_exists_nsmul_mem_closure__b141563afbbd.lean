-- Prove2me | Theorems.hex_64.hex_a7.Thm_P2M_UpperTheory_Reformulated_B_ExistsNsmulMemClosure_exists_nsmul_mem_closure__b141563afbbd
-- name    : P2M_UpperTheory_Reformulated_B_ExistsNsmulMemClosure_exists_nsmul_mem_closure__b141563afbbd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:21.900449+00:00
-- url     : https://prove2.me/theorems/64a72a80-736e-5aa3-8988-7a22013b595f
-- title:
--   P2 M Upper Theory Reformulated B Exists Nsmul Mem Closure exists nsmul mem closure  b141563afbbd: P2 M Upper Theory Reformulated B Exists Nsmul Mem Closure exists nsmul mem closure  b141563afbbd
-- statement:
--   The P2 M Upper Theory Reformulated B Exists Nsmul Mem Closure exists nsmul mem closure  b141563afbbd construction uses the P2 M Upper Theory Reformulated B Exists Nsmul Mem Closure exists nsmul mem closure  b141563afbbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsNsmulMemClosure.lean#L3-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsNsmulMemClosure.lean#L3-L30

import Mathlib
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsNsmulMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ExistsNsmulMemClosure_exists_nsmul_mem_closure__b141563afbbd.{u_1} :
    ∀ {V : Type u_1} [inst : AddCommGroup V]
    [inst_1 : _root_.Module ℚ V] (s : Set V),
    ∀ w ∈ Submodule.span ℚ s, ∃ (k : ℕ), (0 : ℕ) < k ∧ k • w ∈ AddSubgroup.closure s := by sorry

alias «UpperTheory».«Reformulated».«B».«ExistsNsmulMemClosure».«exists_nsmul_mem_closure».«» := P2M_UpperTheory_Reformulated_B_ExistsNsmulMemClosure_exists_nsmul_mem_closure__b141563afbbd
