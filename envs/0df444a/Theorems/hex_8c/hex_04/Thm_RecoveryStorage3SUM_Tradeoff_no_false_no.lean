-- Prove2me | Theorems.hex_8c.hex_04.Thm_RecoveryStorage3SUM_Tradeoff_no_false_no
-- name    : RecoveryStorage3SUM.Tradeoff.no_false_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:48:30.65929+00:00
-- url     : https://prove2.me/theorems/8c04699e-71aa-57f4-a712-45dfebd36a08
-- title:
--   Section 1.1: $z_j\ge\mathrm{count}$ for all $j$ implies $\min_j z_j\ge\mathrm{count}$ (no wrong no)
-- statement:
--   The query never gives a wrong *no* answer, from Section 1.1, p.5 ('a target that has a pair summing to it is always answered yes') and the remark after Claim 4.9, p.13.
--
--   Let $J\ge1$ be the number of runs, let $z_j\in\mathbb Z$ be the value computed in run $j$, and let $\mathrm{count}\in\mathbb Z$. If $\mathrm{count}\le z_j$ for every $j\in[J]$, then
--
--   $$\mathrm{count}\le\min_{j\in[J]}z_j,\qquad\text{so}\qquad\mathrm{count}>0\implies\min_{j\in[J]}z_j>0 .$$
--
--   By Claim 4.9, $z_j(c)\ge\mathrm{count}_{A'\times B'}(c)$ in every run, and the answer for $c$ is *yes* iff $\min_jz_j(c)>0$. Hence every target with $\mathrm{count}_{A'\times B'}(c)>0$ is answered *yes*, whatever the outcome of the preprocessing.
--
--   **Formalization Note** The minimum is `Finset.inf'` over the nonempty index set `Fin J`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('answers yes iff the smallest value is positive ... a target that has a pair summing to it is always answered yes'), p.5; remark after Claim 4.9 ('in any case a target with count_{A'×B'}(c) > 0 is answered yes'), p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1, p.5, and the remark after Claim 4.9, p.13: if every run's value satisfies
`z_j(c) ≥ count_{A'×B'}(c)`, then the minimum over the `J ≥ 1` runs is at least the count; in
particular a target with `count_{A'×B'}(c) > 0` has `min_j z_j(c) > 0` and is answered yes. -/
theorem no_false_no (J : ℕ) (hJ : 0 < J) (z : Fin J → ℤ) (count : ℤ) (hz : ∀ j, count ≤ z j) :
    count ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩) z ∧
      (0 < count → 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩) z) := by sorry

end RecoveryStorage3SUM.Tradeoff
