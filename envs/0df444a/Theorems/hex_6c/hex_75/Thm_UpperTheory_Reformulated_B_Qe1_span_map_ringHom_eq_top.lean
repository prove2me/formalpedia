-- Prove2me | Theorems.hex_6c.hex_75.Thm_UpperTheory_Reformulated_B_Qe1_span_map_ringHom_eq_top
-- name    : UpperTheory.Reformulated.B.Qe1.span_map_ringHom_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:26.420482+00:00
-- url     : https://prove2.me/theorems/6c756c79-9e8e-4ad2-809d-0d67de615299
-- title:
--   Qe1: span map ring Hom eq top
-- statement:
--   The Qe1 construction uses the span map ring Hom eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanMapRingHomEqTop.lean#L3-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanMapRingHomEqTop.lean#L3-L43

import Mathlib
import Definitions.hex_07.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanMapRingHomEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe1.span_map_ringHom_eq_top :
    ∀ {k K G ι : Type} [inst : Field k] [inst_1 : Field K]
    [Fintype ι] [DecidableEq ι] (φ : k →+* K) (f : G → Matrix ι ι k),
    Submodule.span k (Set.range f) = ⊤ → Submodule.span K (Set.range fun (g : G) ↦ (f g).map (⇑φ : k → K)) = ⊤ := by sorry
