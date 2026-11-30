-- Prove2me | Theorems.hex_6b.hex_fd.Thm_UpperTheory_Reformulated_B_ExistsPlace_exists_place
-- name    : UpperTheory.Reformulated.B.ExistsPlace.exists_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:25.902873+00:00
-- url     : https://prove2.me/theorems/6bfdee93-69d8-43c6-a7d8-42fbd8cac3ad
-- title:
--   Exists Place: exists place
-- statement:
--   The Exists Place construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPlace.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPlace.lean#L7-L28

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsPlace.exists_place :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [NumberField.IsCMField E] (q : ℕ),
      Nat.Prime q → ∃ (w : UpperTheory.Reformulated.B.ExistsPlace.Plc E), (↑q : NumberField.RingOfIntegers E) ∈ w.asIdeal := by sorry
