-- Prove2me | Theorems.hex_a2.hex_67.Thm_RecoveryStorage3SUM_Tradeoff_binomial_runs_count
-- name    : RecoveryStorage3SUM.Tradeoff.binomial_runs_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:27:16.69921+00:00
-- url     : https://prove2.me/theorems/a26723be-0c6d-5a18-a78d-3894e11535c3
-- title:
--   Lemma 4.4: the number of bad runs is $\mathrm{Bin}(J,q)$ (counting form)
-- statement:
--   The number of bad runs is binomial. This is the counting form of the distributional claim in the proof of Lemma 4.4 (p.11).
--
--   Let $S$ be a finite set of equally likely outcomes of one run, and $\mathrm{Bad}\subseteq S$ the outcomes for which the run is bad, e.g. not clean for a fixed target. For $J,k\ge0$, among the $|S|^J$ outcomes $f=(f_0,\dots,f_{J-1})\in S^J$ of $J$ independent runs, the number with exactly $k$ bad coordinates is
--
--   $$\Bigl|\Bigl\{f\in S^J:\ \bigl|\{j<J:\ f_j\in\mathrm{Bad}\}\bigr|=k\Bigr\}\Bigr|=\binom Jk\,|\mathrm{Bad}|^k\,|S\setminus\mathrm{Bad}|^{J-k}.$$
--
--   Dividing by $|S|^J$, the number of bad runs follows the binomial distribution $\mathrm{Bin}(J,q)$ with $q=|\mathrm{Bad}|/|S|$, and the number of good runs follows $\mathrm{Bin}(J,1-q)$. The proof of Lemma 4.4 uses exactly this: since each run is clean with probability $1-O(1/\log^2n)$, independently across runs, the number of clean runs is distributed $\mathrm{Bin}(J,1-O(1/\log^2n))$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('each run is clean with probability at least 1 - O(1/log^2 n), independently across runs. Hence the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n))'), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- The binomial law of the number of bad runs, proof of Lemma 4.4, p.11 ("the number of clean
runs is distributed `Bin(J, ·)`"), in counting form: among the `|S|^J` outcomes of `J` independent
uniform draws from `S`, exactly `C(J, k) |Bad|^k |S \ Bad|^{J-k}` have exactly `k` coordinates in
`Bad ⊆ S`; i.e. the number of bad coordinates is `Bin(J, |Bad|/|S|)`. -/
theorem binomial_runs_count {α : Type} [DecidableEq α] (J k : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card = k)).card =
      J.choose k * (Bad.card ^ k * (S \ Bad).card ^ (J - k)) := by sorry

end RecoveryStorage3SUM.Tradeoff
