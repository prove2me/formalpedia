-- Prove2me | Theorems.hex_b3.hex_bf.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_second_moment
-- name    : RecoveryStorage3SUM.Tradeoff.bad_runs_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:06.178062+00:00
-- url     : https://prove2.me/theorems/b3bf845a-8673-555e-a204-83dbf6efa7b5
-- title:
--   Lemma 4.4: $\sum_{f\in S^J}X(X-1)=J(J-1)|\mathrm{Bad}|^2|S|^{J-2}$
-- statement:
--   The second factorial moment of the number of bad runs, in counting form. This concerns the binomial count in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a finite set of equally likely outcomes of one run, and $\mathrm{Bad}\subseteq S$. For a tuple $f\in S^J$ of $J$ independent runs, let $X(f)=|\{j<J:\ f_j\in\mathrm{Bad}\}|$ be the number of bad runs. Then
--
--   $$\sum_{f\in S^J}X(f)\bigl(X(f)-1\bigr)=(J^2-J)\,|\mathrm{Bad}|^2\,|S|^{J-2}.$$
--
--   Dividing by $|S|^J$ gives $\mathbb E[X(X-1)]=J(J-1)q^2$ with $q=|\mathrm{Bad}|/|S|$. Combined with $\mathbb E[X]=Jq$, this gives $\mathrm{Var}\,X=Jq(1-q)$, the variance of $\mathrm{Bin}(J,q)$. In Lemma 4.4, $X$ is the number of runs that are not clean for a fixed target. These two moments are what a second-moment (Chebyshev) argument for the concentration of the number of clean runs needs.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n))'), p.11; second factorial moment of the binomial count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Second factorial moment of the number of bad runs, proof of Lemma 4.4, p.11, in counting form:
with `X(f) = |{j : f j ∈ Bad}|` for `f ∈ S^J` (`Bad ⊆ S`),
`∑_{f ∈ S^J} X(f) (X(f) - 1) = J (J - 1) |Bad|² |S|^{J-2}`; i.e.
`E[X(X-1)] = J(J-1) q²` for `X ~ Bin(J, q)`, so `Var X = J q (1 - q)`. -/
theorem bad_runs_second_moment {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α)
    (hB : Bad ⊆ S) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S),
        (Finset.univ.filter (fun j => f j ∈ Bad)).card *
          ((Finset.univ.filter (fun j => f j ∈ Bad)).card - 1) =
      (J * J - J) * (Bad.card ^ 2 * S.card ^ (J - 2)) := by sorry

end RecoveryStorage3SUM.Tradeoff
