-- Prove2me | Theorems.hex_d8.hex_62.Thm_AutobidInapprox_signal_edge_ros_arith
-- name    : AutobidInapprox.signal_edge_ros_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:23:45.077614+00:00
-- url     : https://prove2.me/theorems/d862c873-e358-5cbe-8c6b-2cefb74fdf82
-- title:
--   Lemma 3.18 arithmetic: a binding RoS constraint forces $x\ge 1-\gamma$
-- statement:
--   This is the computation in the proof of Lemma 3.18 (the welfare gadget for an edge under reserve prices set to $\gamma$-approximate signals).
--
--   In the case analysed there, both the edge autobidder and the incumbent edge autobidder bid $1$ for the incumbent edge item, and the edge autobidder's RoS constraint is binding. If the edge autobidder obtains an $x$ fraction of that item, the binding constraint reads
--   $$1+\varepsilon-\gamma(1+\varepsilon)+x\,\frac{1+\varepsilon}{M}-x=0 .$$
--
--   Let $\varepsilon\ge 0$, $\gamma\le 1$ and $M>1+\varepsilon$, and let $x\in\mathbb R$ satisfy this equation. Then
--   $$x\ \ge\ 1-\gamma .$$
--
--   This is the bound "$x\ge 1-\gamma$" claimed by Lemma 3.18: when no edge multiplier reaches $M$, the edge autobidder still wins at least a $1-\gamma$ fraction of the incumbent edge item. It feeds the welfare lower bound in the soundness half of Theorem 3.19.
--
--   **Formalization Note** Only the algebra is formalized here: the hypothesis is the binding-constraint equation, written with $x\cdot\frac{1+\varepsilon}{M}$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Lemma 3.18, p. 30 (equation 1+eps-gamma(1+eps)+x(1+eps)/M-x=0 implies x>=1-gamma)

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace AutobidInapprox

/-- **Arithmetic in the proof of Lemma 3.18** (arXiv:2602.09110v1, p. 30). If the edge
autobidder's RoS constraint binds, `1 + ε − γ(1+ε) + x(1+ε)/M − x = 0`, with `γ ≤ 1` and
`M > 1 + ε`, then it wins at least a `1 − γ` fraction of the incumbent edge item. -/
theorem signal_edge_ros_arith (ε γ M x : ℝ) (hε : 0 ≤ ε) (hγ : γ ≤ 1) (hM : 1 + ε < M)
    (h : 1 + ε - γ * (1 + ε) + x * ((1 + ε) / M) - x = 0) : 1 - γ ≤ x := by sorry

end AutobidInapprox
