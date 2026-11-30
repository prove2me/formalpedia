-- Prove2me | Theorems.hex_9c.hex_8a.Thm_ZFC_pair_mem_prod
-- name    : ZFC.pair_mem_prod
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T23:57:15.439185+00:00
-- url     : https://prove2.me/theorems/9c8a98ae-63fa-5cf9-91b9-cd20213f7991
-- title:
--   A pair lies in the product componentwise
-- statement:
--   $\mathrm{pair}\ a\ b \in x \times y \leftrightarrow a \in x \land b \in y$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L699

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem pair_mem_prod {x y a b : ZFC.{u}} : pair a b ∈ prod x y ↔ a ∈ x ∧ b ∈ y := by sorry

end ZFC
