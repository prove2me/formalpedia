-- Prove2me | Theorems.hex_ce.hex_7d.Thm_GlobalTheory_Mem_Top_ofObj_ofPt
-- name    : GlobalTheory.Mem.Top.ofObj_ofPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:42.641601+00:00
-- url     : https://prove2.me/theorems/ce7d42b5-534f-5bc0-b908-30cb18c202f0
-- title:
--   Top: of Obj of Pt
-- statement:
--   The Top construction uses the of Obj of Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L85-L85

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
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

theorem GlobalTheory.Mem.Top.ofObj_ofPt {C : FC} (p : Pt C) : ofObj (Obj.ofPt p) = pointObj p := by sorry
