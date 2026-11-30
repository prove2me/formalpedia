-- Prove2me | Theorems.hex_db.hex_31.Thm_RecoveryStorage3SUM_Tradeoff_many_bad_runs_prob
-- name    : RecoveryStorage3SUM.Tradeoff.many_bad_runs_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:32:06.134137+00:00
-- url     : https://prove2.me/theorems/db31daa1-333c-558e-92c4-6f043d5e276c
-- title:
--   Lemma 4.4 without Chernoff: $\Pr[\ge m\text{ of }2m\text{ runs bad}]\le(4q)^m$
-- statement:
--   At least half of the runs are bad only with probability $(4q)^m$. This is a Chernoff-free version of the concentration step in Lemma 4.4 (p.11).
--
--   Let $S$ be a nonempty finite set of equally likely outcomes, $\mathrm{Bad}$ a set of bad outcomes, and $q=|\mathrm{Bad}|/|S|$. Consider $2m$ independent uniform draws $f=(f_0,\dots,f_{2m-1})\in S^{2m}$. Then
--
--   $$\Pr\bigl[\,|\{j<2m:\ f_j\in\mathrm{Bad}\}|\ge m\,\bigr]=\frac{\bigl|\{f\in S^{2m}:\ |\{j:f_j\in\mathrm{Bad}\}|\ge m\}\bigr|}{|S|^{2m}}\ \le\ (4q)^m .$$
--
--   In Lemma 4.4 the draws are the $J=2m$ runs, and a run is bad if it is not clean for a fixed target, which happens with probability $q=O(1/\log^2n)$. Fewer than $J/2$ clean runs means at least $m$ bad runs, which has probability at most $(4q)^m=n^{-\omega(1)}$ for $J=\Theta(\log n)$. A union bound over the $n^{O(1)}$ possible targets then gives Lemma 4.4. The paper uses a Chernoff bound for this step; the elementary bound above suffices.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n)). The proof is completed using a Chernoff bound together with a union bound'), p.11; elementary replacement for the Chernoff step

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Probability form of the Chernoff-free tail bound for Lemma 4.4, p.11: if each of `2m`
independent uniform draws from `S` is bad with probability `q = |Bad|/|S|`, then at least `m` of
them (half) are bad with probability at most `(4q)^m`. With `q = O(1/log² n)` and `J = 2m = Θ(log n)`
this is `n^{-ω(1)}`, enough for the union bound over all targets in Lemma 4.4. -/
theorem many_bad_runs_prob {α : Type} [DecidableEq α] (m : ℕ) (S Bad : Finset α) (hS : 0 < S.card) :
    (((Fintype.piFinset (fun _ : Fin (2 * m) => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) /
        (S.card : ℝ) ^ (2 * m) ≤ (4 * (Bad.card : ℝ) / S.card) ^ m := by sorry

end RecoveryStorage3SUM.Tradeoff
