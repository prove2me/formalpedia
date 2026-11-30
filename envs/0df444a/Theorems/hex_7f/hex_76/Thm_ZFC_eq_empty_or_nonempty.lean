-- Prove2me | Theorems.hex_7f.hex_76.Thm_ZFC_eq_empty_or_nonempty
-- name    : ZFC.eq_empty_or_nonempty
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:35:56.942145+00:00
-- url     : https://prove2.me/theorems/7f76349e-0afe-508a-b5e4-b7ab20ac6e68
-- title:
--   Every set is empty or nonempty
-- statement:
--   Every ZFC set $u$ is either empty or nonempty: $u = \varnothing \lor u.\mathrm{Nonempty}$, where $u.\mathrm{Nonempty}$ means $\exists x,\ x \in u$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L259

import Definitions.hex_67.hex_81.Def_ZFC_core

universe u

namespace ZFC

theorem eq_empty_or_nonempty (u : ZFC) : u = ∅ ∨ u.Nonempty := by sorry

end ZFC
