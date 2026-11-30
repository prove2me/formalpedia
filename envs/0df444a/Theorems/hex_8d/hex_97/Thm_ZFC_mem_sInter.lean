-- Prove2me | Theorems.hex_8d.hex_97.Thm_ZFC_mem_sInter
-- name    : ZFC.mem_sInter
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T14:45:16.423084+00:00
-- url     : https://prove2.me/theorems/8d97917e-60a3-5968-ba7d-9938522d12a9
-- title:
--   Membership in an intersection of sets
-- statement:
--   For a *nonempty* ZFC set $x$, membership in the intersection is membership in every member: $y \in \bigcap_0 x \leftrightarrow \forall z \in x,\ y \in z$. By convention $\bigcap_0 \varnothing = \varnothing$, so nonemptiness is needed.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L448

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem mem_sInter {x y : ZFC} (h : x.Nonempty) : y ∈ ⋂₀ x ↔ ∀ z ∈ x, y ∈ z := by sorry

end ZFC
