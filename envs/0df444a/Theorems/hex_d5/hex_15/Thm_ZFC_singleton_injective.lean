-- Prove2me | Theorems.hex_d5.hex_15.Thm_ZFC_singleton_injective
-- name    : ZFC.singleton_injective
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T15:46:47.152743+00:00
-- url     : https://prove2.me/theorems/d515ed46-616f-5875-9dd0-2edd806fc282
-- title:
--   Singletons are determined by their element
-- statement:
--   The singleton map $x \mapsto \{x\}$ is injective: ZFC sets with the same singleton are equal (use $\bigcup_0$).
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L493

import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega
import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem singleton_injective : Function.Injective (@singleton ZFC ZFC _) := by sorry

end ZFC
