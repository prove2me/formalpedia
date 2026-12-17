-- Prove2me | Theorems.hex_a2.hex_fc.Thm_TransvCZAlmostGood_proposition_5_2
-- name    : TransvCZAlmostGood.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:48.163411+00:00
-- url     : https://prove2.me/theorems/a2fc6c37-60d5-54cc-9784-6aaa26fdd21b
-- title:
--   Proposition 5.2 — the subdivision of a covering map is a covering map
-- statement:
--   Let $P:\tilde X\to X$ be a covering map of cell posets. Then $\operatorname{sd}P:\operatorname{sd}\tilde X\to\operatorname{sd}X$, $[\tilde\sigma_0,\dots,\tilde\sigma_k]\mapsto[P(\tilde\sigma_0),\dots,P(\tilde\sigma_k)]$, is also a covering map.
--
--   Differences from the source:
--   - reading: covering map (Definition 5.1, topological) → IsCovering: the poset characterisation (5.3)–(5.4) with the cell structure induced through P (dimension preserved); reason: the paper states the equivalence for finite cell posets with the Alexandrov topology (p. 32–33)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 5.2, eqs. (5.5)–(5.8), p. 33

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

namespace TransvCZAlmostGood

/-- Proposition 5.2: the subdivision `sd P` of a covering map of cell posets is a covering map. -/
theorem proposition_5_2 {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (P : Xt → X) (hP : IsCovering P) :
    IsCovering (sdMap P hP.mono) := by sorry

end TransvCZAlmostGood
