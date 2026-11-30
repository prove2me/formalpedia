-- Prove2me | Theorems.hex_58.hex_88.Thm_ZFC_mem_of_mem_sInter
-- name    : ZFC.mem_of_mem_sInter
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:16:36.326656+00:00
-- url     : https://prove2.me/theorems/5888c49d-2adf-58de-a6bf-d51494afa6d6
-- title:
--   Elements of an intersection lie in every member
-- statement:
--   If $y \in \bigcap_0 x$ and $z \in x$, then $y \in z$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L464

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_of_mem_sInter {x y z : ZFC} (hy : y ∈ ⋂₀ x) (hz : z ∈ x) : y ∈ z := by sorry

end ZFC
