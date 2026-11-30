-- Prove2me | Theorems.hex_5c.hex_85.Thm_ZFC_mem_iUnion
-- name    : ZFC.mem_iUnion
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T17:29:04.255153+00:00
-- url     : https://prove2.me/theorems/5c859cf1-022f-581c-9310-d7c4cdfbe633
-- title:
--   Membership in an indexed union
-- statement:
--   Membership in the indexed union is membership in some member: $x \in \bigcup_i f\,i \leftrightarrow \exists i,\ x \in f\,i$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L644

import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic

universe u

variable {α : Type*} [Small.{u} α]

namespace ZFC

theorem mem_iUnion {f : α → ZFC.{u}} {x : ZFC.{u}} : x ∈ ⋃ i, f i ↔ ∃ i, x ∈ f i := by sorry

end ZFC
