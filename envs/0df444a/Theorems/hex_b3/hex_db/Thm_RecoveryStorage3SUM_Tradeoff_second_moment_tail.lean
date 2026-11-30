-- Prove2me | Theorems.hex_b3.hex_db.Thm_RecoveryStorage3SUM_Tradeoff_second_moment_tail
-- name    : RecoveryStorage3SUM.Tradeoff.second_moment_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:44:46.612132+00:00
-- url     : https://prove2.me/theorems/b3dbff9c-e851-525d-aafc-efaf581de795
-- title:
--   Lemma 4.4, second moment: $m(m-1)\Pr[X\ge m]\le J(J-1)q^2$
-- statement:
--   A second-moment tail bound for the number of bad runs. It complements the concentration step in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a finite set of equally likely outcomes of one run, $\mathrm{Bad}\subseteq S$, and for $f\in S^J$ let $X(f)=|\{j<J:\ f_j\in\mathrm{Bad}\}|$ be the number of bad runs among $J$ independent runs. For every $m\ge0$,
--
--   $$m(m-1)\cdot\bigl|\{f\in S^J:\ X(f)\ge m\}\bigr|\ \le\ (J^2-J)\,|\mathrm{Bad}|^2\,|S|^{J-2}.$$
--
--   Equivalently, with $q=|\mathrm{Bad}|/|S|$, $\Pr[X\ge m]\le J(J-1)q^2/(m(m-1))$. In Lemma 4.4, $q=O(1/\log^2n)$, and taking $m=J/2$ bounds the probability of fewer than $J/2$ clean runs by $O(q^2)=O(1/\log^4n)$ for a single target. This polynomially-small-in-$\log n$ bound is too weak for the union bound over $n^{O(1)}$ targets. That is why the paper needs an exponential tail, a Chernoff bound or the elementary $(4q)^{J/2}$ bound.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n)). The proof is completed using a Chernoff bound together with a union bound'), p.11; second-moment tail for comparison

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Second-moment tail bound for the number of bad runs (cf. the concentration step of Lemma 4.4,
p.11), in counting form: with `X(f) = |{j : f j ∈ Bad}|` for `f ∈ S^J` (`Bad ⊆ S`),
`m (m - 1) · |{f : X(f) ≥ m}| ≤ J (J - 1) |Bad|² |S|^{J-2}`; i.e.
`Pr[X ≥ m] ≤ J (J - 1) q² / (m (m - 1))` for `X ~ Bin(J, q)`. -/
theorem second_moment_tail {α : Type} [DecidableEq α] (J m : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    m * (m - 1) * ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card ≤
      (J * J - J) * (Bad.card ^ 2 * S.card ^ (J - 2)) := by sorry

end RecoveryStorage3SUM.Tradeoff
