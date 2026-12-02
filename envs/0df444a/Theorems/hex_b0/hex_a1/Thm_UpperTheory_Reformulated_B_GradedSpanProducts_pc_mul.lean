-- Prove2me | Theorems.hex_b0.hex_a1.Thm_UpperTheory_Reformulated_B_GradedSpanProducts_pc_mul
-- name    : UpperTheory.Reformulated.B.GradedSpanProducts.pc_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:30.311128+00:00
-- url     : https://prove2.me/theorems/b0a12b45-3e35-5dd2-a2fc-73f3c6314736
-- title:
--   Graded Span Products: pc mul
-- statement:
--   The Graded Span Products construction uses the pc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/GradedSpanProducts.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/GradedSpanProducts.lean#L14-L34

import Mathlib
import Definitions.hex_e3.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedSpanProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.GradedSpanProducts.pc_mul :
    ∀ {Ω : Type} [inst : Field Ω] {q : ℕ} (w : Fin q → Ω) {a b : ℕ} {x z : Ω},
      x ∈ UpperTheory.Reformulated.B.GradedSpanProducts.pc w a → z ∈ UpperTheory.Reformulated.B.GradedSpanProducts.pc w b → x * z ∈ UpperTheory.Reformulated.B.GradedSpanProducts.pc w (a + b) := by sorry
