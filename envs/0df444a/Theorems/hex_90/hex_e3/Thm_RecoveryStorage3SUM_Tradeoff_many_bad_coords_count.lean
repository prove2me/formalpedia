-- Prove2me | Theorems.hex_90.hex_e3.Thm_RecoveryStorage3SUM_Tradeoff_many_bad_coords_count
-- name    : RecoveryStorage3SUM.Tradeoff.many_bad_coords_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:21:17.84217+00:00
-- url     : https://prove2.me/theorems/90e31710-ee3f-5172-8863-3646f2372a2d
-- title:
--   Lemma 4.4 without Chernoff: $\#\{\ge k\text{ bad of }J\}\le\binom Jk|\mathrm{Bad}|^k|S|^{J-k}$
-- statement:
--   An elementary tail bound for many bad runs, usable instead of the Chernoff bound in Lemma 4.4 (p.11).
--
--   Let $S$ and $\mathrm{Bad}$ be finite sets, and let $J,k\ge0$. Among the tuples $f=(f_0,\dots,f_{J-1})\in S^J$, those with at least $k$ coordinates in $\mathrm{Bad}$ number at most
--
--   $$\binom Jk\,|\mathrm{Bad}|^k\,|S|^{J-k}.$$
--
--   Let $f$ describe $J$ independent uniform draws from $S$, for instance the random choices of the $J$ runs, and let $\mathrm{Bad}$ be the outcomes for which a run is not clean for a fixed target, so each run is bad with probability $q=|\mathrm{Bad}|/|S|$. The statement then says
--   $$\Pr[\text{at least }k\text{ of the }J\text{ runs are bad}]\le\binom Jk q^k\le2^Jq^k .$$
--   In Lemma 4.4, $q=O(1/\log^2n)$ and $J=\Theta(\log n)$. Taking $k=\lceil J/2\rceil$, fewer than $J/2$ clean runs occur with probability at most $(4q)^{J/2}=n^{-\omega(1)}$. This suffices for the union bound over the $n^{O(1)}$ targets, so the Chernoff bound in the proof can be replaced by this counting argument.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 ('the number of clean runs is distributed Bin(J, 1 - O(1/log^2 n)). The proof is completed using a Chernoff bound together with a union bound'), p.11; elementary replacement for the Chernoff step

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Elementary substitute for the Chernoff bound in the proof of Lemma 4.4, p.11, in counting
form: among the `|S|^J` outcomes of `J` independent uniform draws from `S` (e.g. `J` independent
runs), those with at least `k` coordinates in a bad set `Bad` number at most
`C(J, k) |Bad|^k |S|^{J-k}`; so if each run is bad (unclean) with probability `q = |Bad|/|S|`,
then `Pr[at least k bad runs] ≤ C(J, k) q^k ≤ 2^J q^k`. -/
theorem many_bad_coords_count {α : Type} [DecidableEq α] (J k : ℕ) (S Bad : Finset α) :
    ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card ≤
      J.choose k * (Bad.card ^ k * S.card ^ (J - k)) := by sorry

end RecoveryStorage3SUM.Tradeoff
