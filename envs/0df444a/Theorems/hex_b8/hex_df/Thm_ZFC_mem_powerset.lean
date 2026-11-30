-- Prove2me | Theorems.hex_b8.hex_df.Thm_ZFC_mem_powerset
-- name    : ZFC.mem_powerset
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:32:04.061486+00:00
-- url     : https://prove2.me/theorems/b8dfa848-5dd5-5f5b-a784-6700088a39cf
-- title:
--   Membership in the powerset
-- statement:
--   The powerset contains exactly the subsets: $y \in \mathcal{P}(x) \leftrightarrow y \subseteq x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L404

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_powerset {x y : ZFC.{u}} : y ∈ powerset x ↔ y ⊆ x := by sorry

end ZFC
