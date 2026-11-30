-- Prove2me | Theorems.hex_6b.hex_7a.Thm_P2M_Bl_general_b_fact_third______goal1_8a6e23b527cd
-- name    : P2M_Bl_general_b_fact_third______goal1_8a6e23b527cd
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:01:25.286084+00:00
-- url     : https://prove2.me/theorems/6b7a2350-814e-4309-9a35-b0436db0cf83
-- title:
--   P2 M Bl general b fact third      goal1 8a6e23b527cd: P2 M Bl general b fact third      goal1 8a6e23b527cd
-- statement:
--   The P2 M Bl general b fact third      goal1 8a6e23b527cd construction uses the P2 M Bl general b fact third      goal1 8a6e23b527cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactThirdSide/Imports.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactThirdSide/Imports.lean#L5-L36

import Mathlib
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.general_b_fact_third'''''

theorem P2M_Bl_general_b_fact_third______goal1_8a6e23b527cd :
  ∀ {E : Type} [inst : Field.{0} E] [NumberField.{0} E] {V : Type} [inst_2 : AddCommGroup.{0} V]
  [inst_3 : Module.{0, 0} E V] [inst_4 : Module.{0, 0} (NumberField.RingOfIntegers.{0} E) V]
  [IsScalarTower.{0, 0, 0} (NumberField.RingOfIntegers.{0} E) E V]
  (Λ : Submodule.{0, 0} (NumberField.RingOfIntegers.{0} E) V),
  Eq.{1} (Submodule.span.{0, 0} E (SetLike.coe.{0, 0} Λ)) Top.top.{0} →
    ∀ (x : V),
      Exists.{1} fun (d : NumberField.RingOfIntegers.{0} E) ↦
        And (Ne.{1} d 0) (Membership.mem.{0, 0} Λ (HSMul.hSMul.{0, 0, 0} d x)) := by sorry

alias «Bl».«general_b_fact_third'''''».«goal1» := P2M_Bl_general_b_fact_third______goal1_8a6e23b527cd
