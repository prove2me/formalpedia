-- Prove2me | Theorems.hex_6d.hex_d3.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_variance
-- name    : RecoveryStorage3SUM.Tradeoff.bad_runs_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:44:50.795224+00:00
-- url     : https://prove2.me/theorems/6dd36a03-b8ab-5132-832c-bb478c89561e
-- title:
--   Lemma 4.4: $\sum_{f\in S^J}(X-Jq)^2=Jq(1-q)|S|^J$ (binomial variance)
-- statement:
--   The variance of the number of bad runs, in counting form. This concerns the binomial count in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a nonempty finite set of equally likely outcomes of one run, $\mathrm{Bad}\subseteq S$, and $q=|\mathrm{Bad}|/|S|$. For $J\ge2$ and $f\in S^J$ (the outcomes of $J$ independent runs), let $X(f)=|\{j<J:\ f_j\in\mathrm{Bad}\}|$ be the number of bad runs. Then
--
--   $$\sum_{f\in S^J}\bigl(X(f)-Jq\bigr)^2=Jq(1-q)\,|S|^J .$$
--
--   Dividing by $|S|^J$: the number of bad runs has mean $Jq$ and variance $Jq(1-q)$, as for the binomial distribution $\mathrm{Bin}(J,q)$. In Lemma 4.4, $X$ counts the runs that are not clean for a fixed target, with $q=O(1/\log^2n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n))'), p.11; variance of the binomial count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Variance of the number of bad runs, proof of Lemma 4.4, p.11, in counting form: with
`X(f) = |{j : f j ∈ Bad}|` for `f ∈ S^J` (`Bad ⊆ S`, `S ≠ ∅`, `J ≥ 2`) and `q = |Bad|/|S|`,
`∑_{f ∈ S^J} (X(f) - J q)² = J q (1 - q) |S|^J`; i.e. `Var X = J q (1 - q)` for
`X ~ Bin(J, q)`. -/
theorem bad_runs_variance {α : Type} [DecidableEq α] (J : ℕ) (hJ : 2 ≤ J) (S Bad : Finset α)
    (hB : Bad ⊆ S) (hS : 0 < S.card) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S),
        (((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)) ^ 2 =
      J * ((Bad.card : ℝ) / S.card) * (1 - (Bad.card : ℝ) / S.card) * (S.card : ℝ) ^ J := by sorry

end RecoveryStorage3SUM.Tradeoff
