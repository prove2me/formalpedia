-- Prove2me | Theorems.hex_76.hex_f1.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_chebyshev
-- name    : RecoveryStorage3SUM.Tradeoff.bad_runs_chebyshev
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:55:31.459107+00:00
-- url     : https://prove2.me/theorems/76f14429-ce2f-51ac-bbb2-9cfb4634c539
-- title:
--   Lemma 4.4, Chebyshev: $t^2\Pr[|X-Jq|\ge t]\le Jq(1-q)$
-- statement:
--   Chebyshev's inequality for the number of bad runs, in counting form. It concerns the concentration step in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a nonempty finite set of equally likely outcomes of one run, $\mathrm{Bad}\subseteq S$, $q=|\mathrm{Bad}|/|S|$, and $J\ge2$. For $f\in S^J$ let $X(f)=|\{j<J:\ f_j\in\mathrm{Bad}\}|$. For every $t>0$,
--
--   $$t^2\cdot\bigl|\{f\in S^J:\ |X(f)-Jq|\ge t\}\bigr|\ \le\ Jq(1-q)\,|S|^J ,$$
--
--   i.e. $\Pr[|X-Jq|\ge t]\le Jq(1-q)/t^2$ for $X\sim\mathrm{Bin}(J,q)$. In Lemma 4.4, $X$ is the number of runs that are not clean for a fixed target. Chebyshev's inequality bounds the probability of fewer than $J/2$ clean runs only by $O(q/J)$, which is not small enough for the union bound over the $n^{O(1)}$ possible targets. This shows why the paper invokes a Chernoff bound, or an exponential tail such as $(4q)^{J/2}$, at this point.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n)). The proof is completed using a Chernoff bound together with a union bound'), p.11; Chebyshev bound for comparison

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Chebyshev's inequality for the number of bad runs (cf. the concentration step of Lemma 4.4,
p.11), in counting form: with `X(f) = |{j : f j ∈ Bad}|` for `f ∈ S^J`, `q = |Bad|/|S|` and `t > 0`,
`t² · |{f : |X(f) - J q| ≥ t}| ≤ J q (1 - q) |S|^J`; i.e. `Pr[|X - Jq| ≥ t] ≤ J q (1 - q) / t²`. -/
theorem bad_runs_chebyshev {α : Type} [DecidableEq α] (J : ℕ) (hJ : 2 ≤ J) (S Bad : Finset α)
    (hB : Bad ⊆ S) (hS : 0 < S.card) (t : ℝ) (ht : 0 < t) :
    t ^ 2 * (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => t ≤ |((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)|)).card : ℝ) ≤
      J * ((Bad.card : ℝ) / S.card) * (1 - (Bad.card : ℝ) / S.card) * (S.card : ℝ) ^ J := by sorry

end RecoveryStorage3SUM.Tradeoff
