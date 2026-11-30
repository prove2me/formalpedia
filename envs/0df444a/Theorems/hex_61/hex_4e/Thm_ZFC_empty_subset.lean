-- Prove2me | Theorems.hex_61.hex_4e.Thm_ZFC_empty_subset
-- name    : ZFC.empty_subset
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T12:59:51.769404+00:00
-- url     : https://prove2.me/theorems/614ee265-b07d-5af2-835c-0ac144cc9231
-- title:
--   The empty set is a subset of every set
-- statement:
--   For every ZFC set $x$ we have $\varnothing \subseteq x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L243

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem empty_subset (x : ZFC.{u}) : (∅ : ZFC) ⊆ x := by sorry

end ZFC
