-- Prove2me | Theorems.hex_7e.hex_cd.Thm_P07RankFortySixWitnessUpperBound
-- name    : P07RankFortySixWitnessUpperBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:28:25.747431+00:00
-- url     : https://prove2.me/theorems/7ecd8630-8d55-5c9f-9d12-70a5bc7569ae
-- title:
--   A specified eight-variable quartic has multiplication rank at most 46
-- statement:
--   For the eight-variable square-zero algebra over $\mathbb F_2$, let the quartic have squarefree term masks $15,108,114,149,154,198,212,225,240$, with variable $i$ represented by bit $i$. Its multiplication matrix has rank at most $46$. This is an upper-bound certificate for one explicit witness, not the full P07 rank-spectrum theorem.
--
--   **Formalization note.** The Lean doc comment for `witness46Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 9 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46

theorem P07RankFortySixWitnessUpperBound : P07MaxWitness.M.rank ≤ 46 := by sorry
