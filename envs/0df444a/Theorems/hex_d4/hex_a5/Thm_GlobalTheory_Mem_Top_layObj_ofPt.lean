-- Prove2me | Theorems.hex_d4.hex_a5.Thm_GlobalTheory_Mem_Top_layObj_ofPt
-- name    : GlobalTheory.Mem.Top.layObj_ofPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:43.925482+00:00
-- url     : https://prove2.me/theorems/d4a5c6d1-2b64-5fa3-8f40-4aaefcc98fec
-- title:
--   Top: lay Obj of Pt
-- statement:
--   The Top construction uses the lay Obj of Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L92-L92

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

theorem GlobalTheory.Mem.Top.layObj_ofPt {C : FC} (p : Pt C) : layObj (Lay.ofPt p) = pointObj p := by sorry
