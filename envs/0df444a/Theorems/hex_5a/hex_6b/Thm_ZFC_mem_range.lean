-- Prove2me | Theorems.hex_5a.hex_6b.Thm_ZFC_mem_range
-- name    : ZFC.mem_range
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T17:06:24.28175+00:00
-- url     : https://prove2.me/theorems/5a6bfbe3-ecb2-488c-92ca-8a5bc8598479
-- title:
--   Membership in the range of a family
-- statement:
--   A ZFC set $x$ lies in the range of a family $f : \alpha \to \mathsf{ZFC}$ exactly when it is a value of $f$: $x \in \mathrm{range}\ f \leftrightarrow \exists i,\ f\,i = x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L623

import Definitions.hex_58.hex_59.Def_ZFC_range_iUnion
import Mathlib.Logic.Small.Basic

universe u

variable {α : Type*} [Small.{u} α]

namespace ZFC

theorem mem_range {f : α → ZFC.{u}} {x : ZFC.{u}} : x ∈ range f ↔ ∃ i, f i = x := by sorry

end ZFC
