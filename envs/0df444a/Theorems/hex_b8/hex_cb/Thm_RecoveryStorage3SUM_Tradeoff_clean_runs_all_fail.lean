-- Prove2me | Theorems.hex_b8.hex_cb.Thm_RecoveryStorage3SUM_Tradeoff_clean_runs_all_fail
-- name    : RecoveryStorage3SUM.Tradeoff.clean_runs_all_fail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:36:56.394921+00:00
-- url     : https://prove2.me/theorems/b8cb4b70-83a9-5a3b-9f5b-f9706fbe5559
-- title:
--   Corollary 4.11: independent runs in $S$ all fail w.p. $\le q^{k}$ when $|S|\ge k$
-- statement:
--   Independent clean runs all fail with small probability, from the proof of Corollary 4.11, Section 4.3, p.13.
--
--   Let $(\Omega,\mu)$ be a probability space and $(\mathrm{NoRec}_j)_{j\in[J]}$ a family of independent events. Let $S\subseteq[J]$ be a set of runs with $|S|\ge k$, and let $0\le q\le1$ satisfy $\mu(\mathrm{NoRec}_j)\le q$ for every $j\in S$. Then
--
--   $$\mu\Bigl(\bigcap_{j\in S}\mathrm{NoRec}_j\Bigr)\le q^{k}.$$
--
--   In Corollary 4.11, $\mathrm{NoRec}_j$ is the event that $\mathrm{Recover}(r)$ in run $j$ does not output all of $M_r$, and $S$ is the set of runs clean for the target: at least $J/2$ of them w.h.p. by Lemma 4.4. Lemma 4.10 gives $q=O(1/\log n)$. Since the runs are drawn independently, all clean runs fail with probability at most $q^{J/2}$, which is polynomially small for $J=\Theta(\log n)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, proof of Corollary 4.11 ('Fix a target c. W.h.p. at least J/2 runs are clean for c (Lemma 4.4). The runs are tried independently, so Lemma 4.10 together with a union bound over the n^{O(1)} possible targets completes the proof'), p.13

import Mathlib
open MeasureTheory ProbabilityTheory

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Corollary 4.11, p.13: the runs are tried independently, so if the failure events
`NoRec j` (run `j` does not output all of `M_r`) are independent and each has probability at
most `q ≤ 1` on a set `S` of at least `k` runs (e.g. the `≥ J/2` clean runs), then all runs of
`S` fail with probability at most `q^k`. -/
theorem clean_runs_all_fail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : ℕ) (NoRec : Fin J → Set Ω) (hind : iIndepSet NoRec μ)
    (S : Finset (Fin J)) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hS : ∀ j ∈ S, μ.real (NoRec j) ≤ q) (k : ℕ) (hk : k ≤ S.card) :
    μ.real (⋂ j ∈ S, NoRec j) ≤ q ^ k := by sorry

end RecoveryStorage3SUM.Tradeoff
