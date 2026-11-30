-- Prove2me | Theorems.hex_50.hex_bf.Thm_FoundationsML_MultiClass_adaboost_mh_domain_partition_predictions
-- name    : FoundationsML.MultiClass.adaboost_mh_domain_partition_predictions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:22.727852+00:00
-- url     : https://prove2.me/theorems/50bffbae-1c0e-5732-8d78-e673639d401c
-- title:
--   Multi-label domain partitioning: $c_{j\ell}=\frac12\ln(W_+^{j\ell}/W_-^{j\ell})$ gives $Z=2\sum_{j,\ell}\sqrt{W_+^{j\ell}W_-^{j\ell}}$ (Schapire–Singer Eqs. (15)–(16))
-- statement:
--   This is the domain-partitioning analysis for multi-label AdaBoost.MH in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 16, Section 7.1, Eqs. (15)–(16). It extends Section 4.1 to the label-indexed setting of AdaBoost.MH.
--
--   **Setting.**
--
--   - There are $m$ examples with label sets $Y_i\subseteq\mathcal Y=\{1,\dots,k\}$. Write $Y_i[\ell]=+1$ if $\ell\in Y_i$ and $-1$ otherwise.
--   - $D(i,\ell)$ is the AdaBoost.MH distribution on example–label pairs.
--   - A partition $X_1,\dots,X_N$ of the domain assigns each example $i$ to a block $j(i)$. The weak hypothesis predicts $h(x,\ell)=c_{j\ell}$ for $x\in X_j$.
--   - For each block $j$, label $\ell$, and sign $b$, let
--   $$W_b^{j\ell}=\sum_iD(i,\ell)\,[\![x_i\in X_j\wedge Y_i[\ell]=b]\!].$$
--   Assume all $W_{\pm}^{j\ell}>0$.
--
--   **Statement.**
--
--   1. For any predictions $c_{j\ell}$, the normalization factor satisfies
--   $$Z=\sum_{i,\ell}D(i,\ell)\exp\big(-Y_i[\ell]\,c_{j(i)\ell}\big)\ge2\sum_j\sum_\ell\sqrt{W_+^{j\ell}W_-^{j\ell}}.$$
--   2. The choice
--   $$c_{j\ell}=\tfrac12\ln\frac{W_+^{j\ell}}{W_-^{j\ell}}\tag{15}$$
--   attains this bound:
--   $$Z=2\sum_j\sum_\ell\sqrt{W_+^{j\ell}W_-^{j\ell}}.\tag{16}$$
--
--   So (15) gives the optimal confidence-rated predictions for a fixed partition $\mathcal X\times\mathcal Y$ into blocks $X_j\times\{\ell\}$. The value (16) is the splitting criterion a decision-tree weak learner should minimize.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 16, Section 7.1 (Domain-partitioning weak hypotheses), Eqs. (15)-(16). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mh_domain_partition_predictions (m N k : ℕ) (D : Fin m → Fin k → ℝ) (Y : Fin m → Finset (Fin k))
    (blk : Fin m → Fin N) (Wp Wm : Fin N → Fin k → ℝ)
    (hWp : ∀ j l, Wp j l = ∑ i ∈ univ.filter (fun i => blk i = j ∧ l ∈ Y i), D i l)
    (hWm : ∀ j l, Wm j l = ∑ i ∈ univ.filter (fun i => blk i = j ∧ l ∉ Y i), D i l)
    (hpos : ∀ j l, 0 < Wp j l ∧ 0 < Wm j l) :
    (∀ c : Fin N → Fin k → ℝ, 2 * ∑ j, ∑ l, Real.sqrt (Wp j l * Wm j l) ≤
      ∑ i, ∑ l, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) * c (blk i) l))) ∧
    ∑ i, ∑ l, D i l * Real.exp (-((if l ∈ Y i then 1 else -1) *
        (1 / 2 * Real.log (Wp (blk i) l / Wm (blk i) l)))) =
      2 * ∑ j, ∑ l, Real.sqrt (Wp j l * Wm j l) := by sorry

end FoundationsML.MultiClass
