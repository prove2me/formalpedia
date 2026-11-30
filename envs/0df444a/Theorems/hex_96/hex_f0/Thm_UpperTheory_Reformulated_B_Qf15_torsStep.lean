-- Prove2me | Theorems.hex_96.hex_f0.Thm_UpperTheory_Reformulated_B_Qf15_torsStep
-- name    : UpperTheory.Reformulated.B.Qf15.torsStep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:12.737091+00:00
-- url     : https://prove2.me/theorems/96f0b1ae-972a-40cc-a14e-ce207ff13a77
-- title:
--   Qf15: tors Step
-- statement:
--   The Qf15 construction uses the tors Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TorsStep.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TorsStep.lean#L11-L41

import Mathlib
import Definitions.hex_78.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TorsStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf15.torsStep :
    ∀ (A B C : Type) [inst : AddCommGroup A] [inst_1 : AddCommGroup B] [inst_2 : AddCommGroup C] (f : A →+ B) (g : B →+ C)
      (a c : ℕ),
      Function.Exact (⇑f : A → B) (⇑g : B → C) →
        UpperTheory.Reformulated.B.Qf15.CardLe A a → UpperTheory.Reformulated.B.Qf15.TorsLe C c → UpperTheory.Reformulated.B.Qf15.TorsLe B (a * c) := by sorry
