-- Prove2me | Theorems.hex_c9.hex_8f.Thm_ZFC_mem_sUnion_of_mem
-- name    : ZFC.mem_sUnion_of_mem
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:21:34.620335+00:00
-- url     : https://prove2.me/theorems/c98f2e3e-a524-5f37-9add-cd8a4bcdce9e
-- title:
--   Ascending into a union
-- statement:
--   If $y \in z$ and $z \in x$, then $y \in \bigcup_0 x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L469

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_sUnion_of_mem {x y z : ZFC} (hy : y ∈ z) (hz : z ∈ x) : y ∈ ⋃₀ x := by sorry

end ZFC
