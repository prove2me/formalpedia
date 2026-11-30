-- Prove2me | Theorems.hex_63.hex_2b.Thm_ChenCapacityTerminals_Exact_Greedy_greedy_cover_rounds
-- name    : ChenCapacityTerminals.Exact.Greedy.greedy_cover_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:20.648838+00:00
-- url     : https://prove2.me/theorems/632bf94c-4642-5b74-8bd5-9835ff3637f5
-- title:
--   Lemma 2.2: greedy hitting set covers all groups within $(n/d)\ln(m+1)$ selections
-- statement:
--   This is the geometric-decay step in the proof of Lemma 2.2 (size of the greedy common hitting set).
--
--   Let $1\le d\le n$, and let $h_0,h_1,h_2,\dots$ be the numbers of full groups still uncovered after $0,1,2,\dots$ greedy selections. Suppose there are at most $h_0\le m$ groups initially, and that each greedy step hits at least a $d/n$ fraction of the uncovered groups:
--   $$h_{j+1}\,n\le h_j\,(n-d)\qquad\text{for all }j.$$
--   Then every group is covered after more than $(n/d)\ln(m+1)$ selections:
--   $$k>\frac nd\,\ln(m+1)\ \Longrightarrow\ h_k=0 .$$
--
--   In the paper, $h$ uncovered full groups of $d$ tails each give $hd$ incidences on $n$ vertices, so some vertex hits at least $hd/n$ groups. "Geometric decay gives the asserted size" $O\bigl((n/d)\log(2+m)\bigr)$ of the hitting set $D$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, proof of Lemma 2.2: 'With h full groups still uncovered their hd incidences give a vertex that hits at least hd/n groups. Geometric decay gives the asserted size'.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Greedy

theorem greedy_cover_rounds (n d m : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (h : ℕ → ℕ) (h0 : h 0 ≤ m)
    (hstep : ∀ j, h (j + 1) * n ≤ h j * (n - d)) (k : ℕ)
    (hk : (n : ℝ) / d * Real.log (m + 1) < k) : h k = 0 := by sorry

end ChenCapacityTerminals.Exact.Greedy
