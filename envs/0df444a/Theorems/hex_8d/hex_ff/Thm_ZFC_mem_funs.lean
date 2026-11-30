-- Prove2me | Theorems.hex_8d.hex_ff.Thm_ZFC_mem_funs
-- name    : ZFC.mem_funs
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T00:03:29.742748+00:00
-- url     : https://prove2.me/theorems/8dff1ca1-8bed-52ac-85f1-d4b6b7cc3a80
-- title:
--   Membership in the set of functions
-- statement:
--   The set $\mathsf{funs}\ x\ y = y^x$ of all ZFC functions $x \to y$ contains exactly the sets $f$ with $\mathrm{IsFunc}\ x\ y\ f$, i.e. the subsets of $x \times y$ relating each element of $x$ to a unique element of $y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L712

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem mem_funs {x y f : ZFC.{u}} : f ∈ funs x y ↔ IsFunc x y f := by sorry

end ZFC
