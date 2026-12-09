-- Prove2me | Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels
-- name    : DynApproxIdx.Main.monotone_fragment_levels
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:30:03.813922+00:00
-- url     : https://prove2.me/theorems/4dfc4d7d-a24c-5478-8f75-7526cbc0d6fe
-- title:
--   The actual maximum canonical-cover level is monotone under containment
-- statement:
--   For every sequence of shared compression passes, a fragment never has a greater intrinsic level than a word containing it. Every piece in its actual canonical cover lies at or below this level relative to the starting layer, and when the fragment is nonempty at least one piece attains the level exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, Fact 5.2, original lines 807–810, and Section 7, Lemma 7.14, lines 1478–1483. Monotonicity of the actual maximum canonical-cover level used by the partition oracle.

import Definitions.hex_44.hex_ca.Def_DynApproxIdx_Main_FragmentLevel

namespace DynApproxIdx.Main

theorem monotone_fragment_levels (s p q : List ParseSymbol) (ops : List FragmentPass) :
    fragmentLevel s ops ≤ fragmentLevel (p++s++q) ops ∧
    ∀ base : ℕ,
      (∀ a∈fragmentCover base s ops, a.level ≤ base+fragmentLevel s ops) ∧
      (s≠[] → ∃ a∈fragmentCover base s ops, a.level=base+fragmentLevel s ops) := by sorry

end DynApproxIdx.Main
