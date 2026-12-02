-- Prove2me | Theorems.hex_ca.hex_45.Thm_P2M_UpperTheory_Reformulated_B_ContinuousCyclotomicCharacter__cyc_continuous_c543a8865741
-- name    : P2M_UpperTheory_Reformulated_B_ContinuousCyclotomicCharacter__cyc_continuous_c543a8865741
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:36.351805+00:00
-- url     : https://prove2.me/theorems/ca4557f7-de20-5fad-b0d8-8b6b3008aca3
-- title:
--   P2 M Upper Theory Reformulated B Continuous Cyclotomic Character  cyc continuous c543a8865741: P2 M Upper Theory Reformulated B Continuous Cyclotomic Character  cyc continuous c543a8865741
-- statement:
--   The P2 M Upper Theory Reformulated B Continuous Cyclotomic Character  cyc continuous c543a8865741 construction uses the P2 M Upper Theory Reformulated B Continuous Cyclotomic Character  cyc continuous c543a8865741 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CyclotomicCharacterFirst.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CyclotomicCharacterFirst.lean#L32-L40

import Mathlib
import Definitions.hex_4a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CyclotomicCharacterFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ContinuousCyclotomicCharacter__cyc_continuous_c543a8865741 :
    ∀ (F Ω : Type) [inst : Field F] [NumberField F] [inst_2 : Field Ω] [inst_3 : Algebra F Ω] (l : ℕ)
      [inst_4 : Fact (Nat.Prime l)],
      Continuous (⇑(UpperTheory.Reformulated.B.ContinuousCyclotomicCharacter₂.cycBar F Ω l) : UpperTheory.Reformulated.B.ContinuousCyclotomicCharacter₂.G F Ω → (UpperTheory.Reformulated.B.ContinuousCyclotomicCharacter₂.Qbar l)ˣ) := by sorry

alias «UpperTheory».«Reformulated».«B».«ContinuousCyclotomicCharacter₂».«cyc_continuous» := P2M_UpperTheory_Reformulated_B_ContinuousCyclotomicCharacter__cyc_continuous_c543a8865741
