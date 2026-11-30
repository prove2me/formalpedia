-- Prove2me | Theorems.hex_89.hex_9b.Thm_UpperTheory_Reformulated_B_Qh44_ex_comp
-- name    : UpperTheory.Reformulated.B.Qh44.ex_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:45.625052+00:00
-- url     : https://prove2.me/theorems/899b2648-6b62-4397-bf73-94583e4aff78
-- title:
--   Qh44: ex comp
-- statement:
--   The Qh44 construction uses the ex comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExComp.lean#L3-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExComp.lean#L3-L25

import Mathlib
import Definitions.hex_99.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh44.ex_comp :
    ∀ {F M Ω : Type} [inst : Field F] [NumberField F] [inst_2 : Field M]
    [NumberField M] [inst_4 : Field Ω] [inst_5 : Algebra F Ω] [Algebra.IsAlgebraic F Ω] (g : M →+* Ω),
    FiniteDimensional F ↥(IntermediateField.adjoin F (Set.range (⇑g : M → Ω))) := by sorry
