-- Prove2me | Theorems.hex_76.hex_06.Thm_UpperTheory_Reformulated_B_Ra6_irr_iff
-- name    : UpperTheory.Reformulated.B.Ra6.irr_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:51.87573+00:00
-- url     : https://prove2.me/theorems/76065545-ac5c-5342-808a-cc4c110fcb64
-- title:
--   Ra6: irr iff
-- statement:
--   The Ra6 construction uses the irr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrIff.lean#L3-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrIff.lean#L3-L29

import Mathlib
import Definitions.hex_1c.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ra6.irr_iff :
    ∀ {G W : Type} [inst : Group G] [inst_1 : AddCommGroup W]
    [inst_2 : _root_.Module ℂ W] (ρ : Representation ℂ G W),
    ρ.IsIrreducible ↔
      Nontrivial W ∧
        ∀ (N : Submodule ℂ W), (∀ (g : G), ∀ v ∈ N, ((ρ : G → W →ₗ[ℂ] W) g : W → W) v ∈ N) → N = ⊥ ∨ N = ⊤ := by sorry
