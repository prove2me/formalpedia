-- Prove2me | Theorems.hex_92.hex_ac.Thm_Bl_general_b_fact_right_form_goal1
-- name    : Bl.general_b_fact_right_form.goal1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:27:31.018167+00:00
-- url     : https://prove2.me/theorems/92acbd7a-a360-47e6-b189-ecb4826446b8
-- title:
--   general b fact right form: goal1
-- statement:
--   The general b fact right form construction uses the goal1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactRightForm/Imports.lean#L5-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactRightForm/Imports.lean#L5-L50

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.general_b_fact_right_form

theorem Bl.general_b_fact_right_form.goal1 :
  ∀ {R V : Type} [inst : CommRing.{0} R] [IsDomain.{0} R] [inst_2 : AddCommGroup.{0} V] [inst_3 : Module.{0, 0} R V]
  {r : Nat} (e w : Fin r → V),
  LinearIndependent.{0, 0, 0} R e →
    ∀ {α β : R},
      Ne.{1} α 0 →
        Ne.{1} β 0 →
          (∀ (a : Fin r),
              Membership.mem.{0, 0} (Submodule.span.{0, 0} R (Set.range.{0, 1} e)) (HSMul.hSMul.{0, 0, 0} β (w a))) →
            (∀ (l : Fin r),
                Membership.mem.{0, 0} (Submodule.span.{0, 0} R (Set.range.{0, 1} w)) (HSMul.hSMul.{0, 0, 0} α (e l))) →
              LinearIndependent.{0, 0, 0} R w := by sorry
