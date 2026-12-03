-- Prove2me | Theorems.hex_6a.hex_30.Thm_CityHBS_merkle_tree
-- name    : CityHBS.merkle_tree
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:41.483598+00:00
-- url     : https://prove2.me/theorems/6a30b3b3-3934-50ca-b684-12f692bee63f
-- title:
--   Merkle trees: correctness and binding
-- statement:
--   Authentication paths recompute the root; and any leaf value $v\ne L(j)$ with siblings that climb to the root makes the fixed extractor return two distinct inputs on which $h$ collides.
-- source:
--   Merkle, A Certified Digital Signature, CRYPTO 1989, https://doi.org/10.1007/0-387-34805-0_21

import Mathlib
import Definitions.hex_a2.hex_d7.Def_CityHBS

namespace CityHBS

/-- **Merkle trees: correctness and binding.** For every hash `h : Y → Y → Y`, depth `d`
and leaf values `L`: the authentication path of leaf `j` recomputes the root from `L j`;
and any leaf value `v ≠ L j` with siblings `s` that also climbs to the root yields, through
the fixed extractor `extract`, two distinct inputs on which `h` collides. -/
theorem merkle_tree {Y : Type} [DecidableEq Y] (h : Y → Y → Y) (d : ℕ) (L : Leaf d → Y) :
    (∀ j, climb h d (L j) j (authPath h d L j) = root h d L) ∧
    (∀ (v : Y) (j : Leaf d) (s : Fin d → Y), climb h d v j s = root h d L → v ≠ L j →
      ∃ a b, extract h d L v j s = some (a, b) ∧ a ≠ b ∧ h a.1 a.2 = h b.1 b.2) := by
  sorry

end CityHBS
