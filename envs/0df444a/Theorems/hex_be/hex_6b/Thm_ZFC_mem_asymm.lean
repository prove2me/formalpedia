-- Prove2me | Theorems.hex_be.hex_6b.Thm_ZFC_mem_asymm
-- name    : ZFC.mem_asymm
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:41:30.102054+00:00
-- url     : https://prove2.me/theorems/be6bee5f-3439-5233-9456-a45673cecf13
-- title:
--   Membership is asymmetric
-- statement:
--   Membership in the ZFC universe is asymmetric: $x \in y \to y \notin x$ (a consequence of well-foundedness of $\in$).
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L565

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem mem_asymm {x y : ZFC} : x ∈ y → y ∉ x := by sorry

end ZFC
