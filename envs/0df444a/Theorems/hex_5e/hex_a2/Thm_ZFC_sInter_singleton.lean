-- Prove2me | Theorems.hex_5e.hex_a2.Thm_ZFC_sInter_singleton
-- name    : ZFC.sInter_singleton
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:39:01.939217+00:00
-- url     : https://prove2.me/theorems/5ea2d707-0357-58dd-84c3-e68edc86e539
-- title:
--   Intersection of a singleton
-- statement:
--   The intersection of the singleton $\{x\}$ is $x$ itself: $\bigcap_0 \{x\} = x$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L480

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem sInter_singleton {x : ZFC.{u}} : ⋂₀ ({x} : ZFC) = x := by sorry

end ZFC
