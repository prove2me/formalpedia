-- Prove2me | Theorems.hex_72.hex_5e.Thm_UpperTheory_Reformulated_B_Ra7_exists_span_mod_sq
-- name    : UpperTheory.Reformulated.B.Ra7.exists_span_mod_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:54.682099+00:00
-- url     : https://prove2.me/theorems/725e2b63-4818-4749-b23e-d24485e5fad0
-- title:
--   Ra7: exists span mod sq
-- statement:
--   The Ra7 construction uses the exists span mod sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSpanModSq.lean#L3-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSpanModSq.lean#L3-L71

import Mathlib
import Definitions.hex_ae.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSpanModSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ra7.exists_span_mod_sq :
    ∀ {O R K : Type} [inst : CommRing O]
    [inst_1 : CommRing R] [inst_2 : Algebra O R] [IsNoetherianRing R] [inst_4 : CommRing K] [inst_5 : Algebra O K]
    (y : R →ₐ[O] K),
    Module.Finite O ↥y.range →
      ∃ (s : Finset R), ∀ (a : R), ∃ b ∈ Submodule.span O (↑s : Set R), a - b ∈ RingHom.ker y ^ (2 : ℕ) := by sorry
