-- Prove2me | Theorems.hex_a3.hex_42.Thm_ZFC_mem_inter
-- name    : ZFC.mem_inter
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:11:38.428453+00:00
-- url     : https://prove2.me/theorems/a3424a2c-0ab6-5f76-9fa0-02157c238fe3
-- title:
--   Membership in a binary intersection
-- statement:
--   For ZFC sets, $z \in x \cap y \leftrightarrow z \in x \land z \in y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

variable {x y z : ZFC.{u}}

namespace ZFC

theorem mem_inter : z ∈ x ∩ y ↔ z ∈ x ∧ z ∈ y := by sorry

end ZFC
