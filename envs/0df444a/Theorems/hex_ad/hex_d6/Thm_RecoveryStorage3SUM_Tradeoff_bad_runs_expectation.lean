-- Prove2me | Theorems.hex_ad.hex_d6.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_expectation
-- name    : RecoveryStorage3SUM.Tradeoff.bad_runs_expectation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:10.208607+00:00
-- url     : https://prove2.me/theorems/add6b2c1-d074-5715-bf1b-7b19d71a43da
-- title:
--   Lemma 4.4: $\sum_{f\in S^J}\#\{j:f_j\in\mathrm{Bad}\}=J|\mathrm{Bad}||S|^{J-1}$
-- statement:
--   The expected number of bad runs, in counting form. This is linearity of expectation in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a finite set of equally likely outcomes of one run, and $\mathrm{Bad}\subseteq S$ the outcomes for which a run is bad, e.g. not clean for a fixed target. For $J\ge0$,
--
--   $$\sum_{f\in S^J}\bigl|\{j<J:\ f_j\in\mathrm{Bad}\}\bigr|=J\,|\mathrm{Bad}|\,|S|^{J-1}.$$
--
--   Dividing by $|S|^J$: for $J$ independent runs, the expected number of bad runs equals $Jq$ with $q=|\mathrm{Bad}|/|S|$, which is the mean of the binomial distribution $\mathrm{Bin}(J,q)$. In Lemma 4.4 each run is unclean for a fixed target with probability $q=O(1/\log^2n)$, so the expected number of unclean runs among the $J=\Theta(\log n)$ runs is $O(1/\log n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('each run is clean with probability at least 1 - O(1/log^2 n), independently across runs. Hence the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n))'), p.11; mean of the binomial count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Expected number of bad runs, proof of Lemma 4.4, p.11, in counting form (linearity of
expectation): summed over the `|S|^J` outcomes of `J` independent uniform draws from `S`, the number
of coordinates in `Bad ⊆ S` totals `J |Bad| |S|^{J-1}`; i.e. the expected number of bad (unclean)
runs is `J q` with `q = |Bad|/|S|`, the mean of `Bin(J, q)`. -/
theorem bad_runs_expectation {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S), (Finset.univ.filter (fun j => f j ∈ Bad)).card =
      J * (Bad.card * S.card ^ (J - 1)) := by sorry

end RecoveryStorage3SUM.Tradeoff
