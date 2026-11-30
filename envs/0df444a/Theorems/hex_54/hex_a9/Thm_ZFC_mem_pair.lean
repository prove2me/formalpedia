-- Prove2me | Theorems.hex_54.hex_a9.Thm_ZFC_mem_pair
-- name    : ZFC.mem_pair
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:51:22.605458+00:00
-- url     : https://prove2.me/theorems/54a9d272-14e8-4092-91b3-219bbcdffe92
-- title:
--   Membership in an unordered pair
-- statement:
--   An element $x$ belongs to the unordered pair $\{y, z\}$ if and only if $x = y$ or $x = z$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L318

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

universe u

namespace ZFC

theorem mem_pair {x y z : ZFC.{u}} : x ∈ ({y, z} : ZFC) ↔ x = y ∨ x = z := by sorry

end ZFC
