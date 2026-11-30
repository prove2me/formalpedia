-- Prove2me | Theorems.hex_9d.hex_6e.Thm_GlobalTheory_Mem_Top_pointProperty_and
-- name    : GlobalTheory.Mem.Top.pointProperty_and
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:53:46.002141+00:00
-- url     : https://prove2.me/theorems/9d6e0408-41fd-5dd2-b6f8-9970f1d53db9
-- title:
--   Top: point Property and
-- statement:
--   The Top construction uses the point Property and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L114-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L114-L114

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField

theorem GlobalTheory.Mem.Top.pointProperty_and (Q Q' : ∀ D : D7, Obj2 D → Prop) : pointPropertyOfObjects (fun D O => Q D O ∧ Q' D O) = (pointPropertyOfObjects Q).and (pointPropertyOfObjects Q') := by sorry
