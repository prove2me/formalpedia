-- Prove2me | Theorems.hex_7f.hex_ed.Thm_ZFC_mem_insert_iff
-- name    : ZFC.mem_insert_iff
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:41:03.581052+00:00
-- url     : https://prove2.me/theorems/7fedd6ab-47d5-55af-86e4-a1f23f2396fc
-- title:
--   Membership in an insertion
-- statement:
--   For ZFC sets, $x \in \mathrm{insert}\ y\ z \leftrightarrow x = y \lor x \in z$; inserting $y$ into $z$ produces the set $\{y\} \cup z$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L290

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

universe u

namespace ZFC

theorem mem_insert_iff {x y z : ZFC.{u}} : x ∈ insert y z ↔ x = y ∨ x ∈ z := by sorry

end ZFC
