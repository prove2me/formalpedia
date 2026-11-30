-- Prove2me | Theorems.hex_bb.hex_71.Thm_ZFC_mem_sdiff
-- name    : ZFC.mem_sdiff
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:20:29.752339+00:00
-- url     : https://prove2.me/theorems/bb718484-79e4-5b3a-9178-023001a8aac3
-- title:
--   Membership in a set difference
-- statement:
--   For ZFC sets, $z \in x \setminus y \leftrightarrow z \in x \land z \notin y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

variable {x y z : ZFC.{u}}

namespace ZFC

theorem mem_sdiff : z ∈ x \ y ↔ z ∈ x ∧ z ∉ y := by sorry

end ZFC
