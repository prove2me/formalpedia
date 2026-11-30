-- Prove2me | Theorems.hex_a4.hex_8f.Thm_UpperTheory_Reformulated_B_Qe20_irrCases
-- name    : UpperTheory.Reformulated.B.Qe20.irrCases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:31.69918+00:00
-- url     : https://prove2.me/theorems/a48f218f-8a61-4786-9676-886e431ad21d
-- title:
--   Qe20: irr Cases
-- statement:
--   The Qe20 construction uses the irr Cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrCases.lean#L3-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrCases.lean#L3-L12

import Mathlib
import Definitions.hex_08.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe20.irrCases :
    ∀ {G V : Type} [inst : Group G]
    [inst_1 : AddCommGroup V] [inst_2 : _root_.Module ℂ V] (ρ : Representation ℂ G V),
    ρ.IsIrreducible →
      ∀ (W : Submodule ℂ V), (∀ (g : G), ∀ v ∈ W, ((ρ : G → V →ₗ[ℂ] V) g : V → V) v ∈ W) → W = ⊥ ∨ W = ⊤ := by sorry
