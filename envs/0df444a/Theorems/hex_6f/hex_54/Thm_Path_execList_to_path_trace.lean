-- Prove2me | Theorems.hex_6f.hex_54.Thm_Path_execList_to_path_trace
-- name    : Path.execList_to_path_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T20:59:36.825237+00:00
-- url     : https://prove2.me/theorems/6f541406-0fcb-4e4a-8dfb-8b5d39d6a1d3
-- title:
--   Path: exec List to path trace
-- statement:
--   The trace of an execList_to_path is exactly the original list.
--
--   Source: https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Family/Path.lean#L177-L180
-- source:
--   https://github.com/vikraman/event-structures/blob/cbc44b31dd3613d03da2735597d48fb9d4872fdf/EventStructures/Family/Path.lean#L177-L180

import Definitions.hex_1a.hex_c7.Def_EventStructures_Family_Basic
import Definitions.hex_3c.hex_5f.Def_EventStructures_Family_Trace
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Nat.Find
import Definitions.hex_a9.hex_a8.Def_EventStructures_Family_Path
set_option autoImplicit true
variable {L : Type*} (F : ConfFamily L)
open ConfFamily
local infix:50 " ⊢ " => enables F
open Path

theorem Path.execList_to_path_trace {c₁ c₂ : Conf F} {t : List F.Event}
    (h : ExecList F c₁ t c₂) :
    trace F (execList_to_path (F := F) h) = t := by sorry
