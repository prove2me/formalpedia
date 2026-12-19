-- Prove2me | Theorems.hex_92.hex_63.Thm_PosNegVotes_theorem_2_pav_avgsat
-- name    : PosNegVotes.theorem_2_pav_avgsat
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:23.83961+00:00
-- url     : https://prove2.me/theorems/9263e55e-d62e-5724-8504-3afe8be91853
-- title:
--   Theorem 2 — every PAV outcome gives every $\ell$-cohesive group average satisfaction $\ge (1 - \frac{2}{k+4})\ell - \frac32$
-- statement:
--   Consider an election $E$ and let $W$ be an outcome of PAV for positive and negative votes. For each $\ell$-cohesive $S \subseteq V$ (Definition 1),
--   $$\mathrm{avgsat}_S(W) \ge (1 - \varepsilon)\ell - \tfrac32, \qquad \varepsilon := \frac{2}{k + 4}.$$
--
--   Differences from the source:
--   - generalization: ℓ-cohesive S (ℓ the group’s claim, an integer in the paper’s discussion) → every real ℓ; reason: Definition 1 does not restrict ℓ; integer ℓ is a special case, and the proof bounds avgsat by (1 − ε)·|S|/n·(|D_S| + min(k, |A_S|)) − 3/2 directly; checked on 4,000 random instances
--   - encoding: PAV maximises over feasible outcomes ⊆ C ∪ ¬C → committees W ⊆ C with |W| ≤ k maximising the score of their complete outcome P(W); C ∪ ¬C as C ⊕ C; reason: completing an outcome never lowers the PAV score (PDF pp. 6, 9); the maximisers and their utilities are the same
--   - encoding: avgsat_S undefined for S = ∅ → S = ∅ allowed, with avgsat_∅ = 0; reason: ∅ is ℓ-cohesive only for ℓ ≤ 0, where the bound is ≤ −3/2; no instance of the source changes
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 2, PDF p. 8 (proof PDF pp. 8–11)

import Mathlib
import Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV

namespace PosNegVotes

/-- **Theorem 2** (arXiv:2503.01985v2, PDF p. 8): let `W` be an outcome of PAV for positive and
negative votes. For each `ℓ`-cohesive `S ⊆ V`,
`avgsat_S(W) ⩾ (1 − ε)ℓ − 3/2`, where `ε := 2/(k + 4)`.

**Formalization Note** `ℓ` ranges over all reals (Definition 1 does not restrict it); this
contains every integer `ℓ`. `S = ∅` is included: then `ℓ ⩽ 0` and `avgsat_∅ = 0` (Lean
convention), so the inequality holds trivially there. -/
theorem theorem_2_pav_avgsat {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (E : Election V C) (W : Finset C) (hW : E.IsPAVOutcome W)
    (S : Finset V) (ℓ : ℝ) (hS : E.IsCohesive S ℓ) :
    (1 - 2 / ((E.k : ℝ) + 4)) * ℓ - 3 / 2 ≤ E.avgsat S W := by sorry

end PosNegVotes
