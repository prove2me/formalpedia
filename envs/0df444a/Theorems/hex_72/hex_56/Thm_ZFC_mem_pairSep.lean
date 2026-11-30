-- Prove2me | Theorems.hex_72.hex_56.Thm_ZFC_mem_pairSep
-- name    : ZFC.mem_pairSep
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T23:32:46.563236+00:00
-- url     : https://prove2.me/theorems/72562f80-4548-467e-873b-871d95826329
-- title:
--   Membership in a separated set of pairs
-- statement:
--   The pair separation $\{(a,b) \in x \times y \mid p\,a\,b\}$ contains exactly the pairs from $x \times y$ satisfying $p$: $z \in \mathrm{pairSep}\ p\ x\ y \leftrightarrow \exists a \in x,\ \exists b \in y,\ z = \mathrm{pair}\ a\ b \land p\,a\,b$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L670

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod

universe u

namespace ZFC

theorem mem_pairSep {p : ZFC.{u} → ZFC.{u} → Prop} {x y z : ZFC.{u}} : z ∈ pairSep p x y ↔ ∃ a ∈ x, ∃ b ∈ y, z = pair a b ∧ p a b := by sorry

end ZFC
