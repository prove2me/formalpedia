-- Prove2me | Theorems.hex_94.hex_ae.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_poisson_tail
-- name    : RecoveryStorage3SUM.Tradeoff.bad_runs_poisson_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:47:09.861332+00:00
-- url     : https://prove2.me/theorems/94ae0d6b-ba92-5021-9e10-df7b5191a763
-- title:
--   Lemma 4.4 without Chernoff: $\Pr[\ge k\text{ bad runs}]\le(Jq)^k/k!$
-- statement:
--   A Poisson-type tail for the number of bad runs. It can replace the Chernoff bound in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a nonempty finite set of equally likely outcomes of one run, $\mathrm{Bad}$ a set of bad outcomes, and $q=|\mathrm{Bad}|/|S|$. For integers $0\le k\le J$, among $J$ independent uniform runs $f\in S^J$,
--
--   $$\Pr\bigl[\,|\{j<J:\ f_j\in\mathrm{Bad}\}|\ge k\,\bigr]\ \le\ \frac{(Jq)^k}{k!} .$$
--
--   The bound is of Poisson type: $Jq$ is the expected number of bad runs, and the tail decays like that of a Poisson variable with that mean. In Lemma 4.4, a run is not clean for a fixed target with probability $q=O(1/\log^2n)$, so $Jq=O(1/\log n)$ for $J=\Theta(\log n)$ runs. Taking $k=J/2$, the probability of fewer than $J/2$ clean runs is at most $(Jq)^{J/2}/(J/2)!=n^{-\omega(1)}$. This comfortably survives the union bound over the $n^{O(1)}$ targets.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n)). The proof is completed using a Chernoff bound together with a union bound'), p.11; Poisson-type replacement for the Chernoff step

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Poisson-type tail for the number of bad runs (cf. the Chernoff step of Lemma 4.4, p.11): among
`J` independent uniform draws from `S`, each bad with probability `q = |Bad|/|S|`, at least `k` are
bad with probability at most `(J q)^k / k!`. With `J q = O(1/log n)` (Lemma 4.4) this is far
smaller than needed for the union bound over all targets. -/
theorem bad_runs_poisson_tail {α : Type} [DecidableEq α] (J k : ℕ) (hk : k ≤ J) (S Bad : Finset α)
    (hS : 0 < S.card) :
    (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) /
        (S.card : ℝ) ^ J ≤ (J * ((Bad.card : ℝ) / S.card)) ^ k / (k.factorial : ℝ) := by sorry

end RecoveryStorage3SUM.Tradeoff
