-- Prove2me | Theorems.hex_c4.hex_d9.Thm_ZFC_sUnion_empty
-- name    : ZFC.sUnion_empty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:51:00.423656+00:00
-- url     : https://prove2.me/theorems/c4d9b5f8-da27-58d0-8602-4070bfc8b931
-- title:
--   The union of the empty set
-- statement:
--   The union of the empty set is empty: $\bigcup_0 \varnothing = \varnothing$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L457

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sUnion_empty : ⋃₀ (∅ : ZFC.{u}) = ∅ := by sorry

end ZFC
