-- Prove2me | Theorems.hex_a2.hex_1e.Thm_FoundationsML_MultiClass_confidence_rated_domain_partition_predictions
-- name    : FoundationsML.MultiClass.confidence_rated_domain_partition_predictions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:02.381107+00:00
-- url     : https://prove2.me/theorems/a21eb812-00af-5d21-9fed-601e6dbd5a54
-- title:
--   Optimal predictions for domain-partitioning weak hypotheses: $Z=2\sum_j\sqrt{W_+^jW_-^j}$ (Schapire–Singer Eqs. (8)–(10))
-- statement:
--   This is the analysis of domain-partitioning weak hypotheses in Section 4.1 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 9–10, Eqs. (7)–(10). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH. The criterion (10) coincides with the splitting criterion $2\sqrt{q(1-q)}$ of Kearns and Mansour.
--
--   **Setting.** Let $D(i)$, $i=1,\dots,m$, be weights on the training examples, with labels $y_i\in\{-1,+1\}$. A partition of the domain into blocks $X_1,\dots,X_N$ assigns to each example its block $j(i)$. A weak hypothesis respecting the partition predicts a constant $c_j\in\mathbb R$ on block $X_j$. For each block $j$ and label $b\in\{-1,+1\}$, let
--   $$W_b^j=\sum_{i:\,x_i\in X_j,\ y_i=b}D(i),$$
--   and assume $W_+^j,W_-^j>0$.
--
--   **Statement.**
--
--   1. Eq. (8). For every choice of predictions $c=(c_j)$,
--   $$Z(c)=\sum_iD(i)\exp(-y_ic_{j(i)})=\sum_j\big(W_+^je^{-c_j}+W_-^je^{c_j}\big).$$
--   2. For every $c$,
--   $$Z(c)\ge2\sum_j\sqrt{W_+^jW_-^j}.$$
--   3. Eqs. (9)–(10). The choice $c_j=\tfrac12\ln(W_+^j/W_-^j)$ attains this bound:
--   $$Z=2\sum_j\sqrt{W_+^jW_-^j}.$$
--
--   So the optimal confidence on each block is half the log-odds of its weighted labels, and the resulting value of $Z$ serves as a splitting criterion for growing decision trees as weak hypotheses.
--
--   **Formalization Note.** Blocks are indexed by `Fin N`, and the block map is a function `blk`. The positivity of $W_\pm^j$ is assumed, as the source's choice (9) requires; the source's smoothed variant (Section 4.2) handles empty cells.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 9-10, Section 4.1, Eqs. (7)-(10). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem confidence_rated_domain_partition_predictions (m N : ℕ) (D y : Fin m → ℝ) (blk : Fin m → Fin N)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (Wp Wm : Fin N → ℝ)
    (hWp : ∀ j, Wp j = ∑ i ∈ univ.filter (fun i => blk i = j ∧ y i = 1), D i)
    (hWm : ∀ j, Wm j = ∑ i ∈ univ.filter (fun i => blk i = j ∧ y i = -1), D i)
    (hpos : ∀ j, 0 < Wp j ∧ 0 < Wm j) :
    (∀ c : Fin N → ℝ, ∑ i, D i * Real.exp (-(y i * c (blk i))) =
      ∑ j, (Wp j * Real.exp (-c j) + Wm j * Real.exp (c j))) ∧
    (∀ c : Fin N → ℝ, 2 * ∑ j, Real.sqrt (Wp j * Wm j) ≤ ∑ i, D i * Real.exp (-(y i * c (blk i)))) ∧
    ∑ i, D i * Real.exp (-(y i * (1 / 2 * Real.log (Wp (blk i) / Wm (blk i))))) =
      2 * ∑ j, Real.sqrt (Wp j * Wm j) := by sorry

end FoundationsML.MultiClass
