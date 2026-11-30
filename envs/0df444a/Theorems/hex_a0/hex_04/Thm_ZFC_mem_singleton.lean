-- Prove2me | Theorems.hex_a0.hex_04.Thm_ZFC_mem_singleton
-- name    : ZFC.mem_singleton
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:46:19.475568+00:00
-- url     : https://prove2.me/theorems/a004dad9-39b0-5f6d-b67a-6711db7758a7
-- title:
--   Membership in a singleton
-- statement:
--   The only member of the singleton $\{y\}$ is $y$ itself: $x \in \{y\} \leftrightarrow x = y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L303

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega

universe u

namespace ZFC

theorem mem_singleton {x y : ZFC.{u}} : x ∈ ({y} : ZFC.{u}) ↔ x = y := by sorry

end ZFC
