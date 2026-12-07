-- Prove2me | Theorems.hex_bf.hex_1d.Thm_IntrinsicCutCost_lemma_C_1
-- name    : IntrinsicCutCost.lemma_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.905802+00:00
-- url     : https://prove2.me/theorems/bf1d1d0a-3f4a-5486-a81e-60241b38a3de
-- title:
--   Lemma C.1: bounded-degree vertex expanders on every vertex count
-- statement:
--   For every integer $m\ge2$ there is a simple graph $E_m$ on $m$ vertices with maximum degree at most $32$ such that
--
--   $$
--   |N_{E_m}(S)|\ge|S|/4\quad\text{for every vertex set }S\text{ with }0<|S|\le m/2,
--   $$
--
--   where $N_{E_m}(S)$ is the set of vertices outside $S$ with a neighbour in $S$. In particular at least $|S|/4$ edges of $E_m$ leave every such $S$.
--
--   This expander supply is the input of the expanding presentations of Theorem 5.1.
--
--   Differences from the source: none.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma C.1, eqs. (C.1)-(C.2), pp. 47-48

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus

namespace IntrinsicCutCost

open Matrix

/-- Lemma C.1 (arXiv:2609.39705v2, p. 47): for every `m ≥ 2` there is a simple graph on `m`
vertices with maximum degree at most `32` such that `|N(S)| ≥ |S|/4` for every `S` with
`0 < |S| ≤ m/2`; in particular at least `|S|/4` edges leave every such `S`. -/
theorem lemma_C_1 (m : ℕ) (hm : 2 ≤ m) :
    ∃ E : SimpleGraph (Fin m), IsC1Expander E ∧
      ∀ S : Finset (Fin m), 0 < S.card → (S.card : ℝ) ≤ (m : ℝ) / 2 →
        (S.card : ℝ) / 4 ≤ edgeBdryCard E S := by sorry

end IntrinsicCutCost
