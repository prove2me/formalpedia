-- Prove2me | Theorems.hex_96.hex_53.Thm_ZFC_mem_sUnion
-- name    : ZFC.mem_sUnion
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:38:39.438611+00:00
-- url     : https://prove2.me/theorems/96536cb7-fbd3-5d58-9ccd-42cdb4b04f9f
-- title:
--   Membership in a union of sets
-- statement:
--   An element belongs to the union $\bigcup_0 x$ of a ZFC set $x$ exactly when it belongs to some member of $x$: $y \in \bigcup_0 x \leftrightarrow \exists z \in x,\ y \in z$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L444

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_sUnion {x y : ZFC.{u}} : y ∈ ⋃₀ x ↔ ∃ z ∈ x, y ∈ z := by sorry

end ZFC
