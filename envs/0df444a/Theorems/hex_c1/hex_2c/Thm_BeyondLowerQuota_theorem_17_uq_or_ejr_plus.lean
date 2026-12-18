-- Prove2me | Theorems.hex_c1.hex_2c.Thm_BeyondLowerQuota_theorem_17_uq_or_ejr_plus
-- name    : BeyondLowerQuota.theorem_17_uq_or_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:50.166691+00:00
-- url     : https://prove2.me/theorems/c12c0bdd-906f-5118-ab3e-4ca413694da6
-- title:
--   Theorem 17 — Thiele rules of Balinski–Young divisor type select committees satisfying UQ or EJR+
-- statement:
--   Let $w$ be a weight function with strictly positive weights for which there exists $\alpha>0$ such that $(i-1)<\alpha/w(i)\le i$ for all $i\in\mathbb N_{>0}$, or $(i-1)\le\alpha/w(i)<i$ for all $i\in\mathbb N_{>0}$. Then on every instance every committee selected by the simple $w$-Thiele rule satisfies UQ or EJR+.
--
--   Differences from the source: none.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Theorem 17, printed p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Theorem 17** (arXiv:2606.19968v1, printed p. 15, PDF p. 16). Let `w = (w(1), w(2), …)` be a
weight function with strictly positive weights for which there exists an `α ∈ ℝ_{>0}` satisfying
`(i − 1) < α/w(i) ≤ i` for all `i ∈ ℕ_{>0}` or `(i − 1) ≤ α/w(i) < i` for all `i ∈ ℕ_{>0}`. Then
any committee selected by the simple `w`-Thiele rule satisfies either UQ or EJR+. -/
theorem theorem_17_uq_or_ejr_plus (w : ℕ → ℝ) (hw : IsWeightFunction w)
    (hpos : ∀ i : ℕ, 1 ≤ i → 0 < w i)
    (hα : ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / w i ∧ α / w i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / w i ∧ α / w i < i)))
    (E : Election V C) : ∀ W ∈ E.thieleRule w, E.UQ W ∨ E.EJRPlus W := by sorry

end BeyondLowerQuota
