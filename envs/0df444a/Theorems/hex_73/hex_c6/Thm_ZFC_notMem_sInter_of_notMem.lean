-- Prove2me | Theorems.hex_73.hex_c6.Thm_ZFC_notMem_sInter_of_notMem
-- name    : ZFC.notMem_sInter_of_notMem
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:27:14.558718+00:00
-- url     : https://prove2.me/theorems/73c6704a-feca-5b2d-8d7c-3bcdcd636e66
-- title:
--   Failing one member excludes from the intersection
-- statement:
--   If $y \notin z$ for some $z \in x$, then $y \notin \bigcap_0 x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L472

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem notMem_sInter_of_notMem {x y z : ZFC} (hy : y ∉ z) (hz : z ∈ x) : y ∉ ⋂₀ x := by sorry

end ZFC
