-- Prove2me | Theorems.hex_b9.hex_2e.Thm_P07RankFortySixWitnessLowerBound
-- name    : P07RankFortySixWitnessLowerBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:27:03.815959+00:00
-- url     : https://prove2.me/theorems/b92e5706-a4b2-5e7e-8189-203d9e0c5cbb
-- title:
--   A specified eight-variable quartic has multiplication rank at least 46
-- statement:
--   For the eight-variable square-zero algebra over $\mathbb F_2$, let the quartic have squarefree term masks $15,108,114,149,154,198,212,225,240$, with variable $i$ represented by bit $i$. Its multiplication matrix has rank at least $46$. This is a lower-bound certificate for one explicit witness, not the full P07 rank-spectrum theorem.
--
--   **Formalization note.** The Lean doc comment for `witness46Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 9 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46

theorem P07RankFortySixWitnessLowerBound : 46 ≤ P07MaxWitness.M.rank := by sorry
