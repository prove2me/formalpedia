-- Prove2me | Theorems.hex_8d.hex_55.Thm_PosNegVotes_theorem_1_phragmen_pjr_propdegree
-- name    : PosNegVotes.theorem_1_phragmen_pjr_propdegree
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:51.1797+00:00
-- url     : https://prove2.me/theorems/8d55d7c1-b2f8-5d0c-b5f3-71fd6534a947
-- title:
--   Theorem 1 — Phragmén's rule gives strongly $\ell$-cohesive groups PJR and average satisfaction $\ge (\ell-1)/2$
-- statement:
--   Let $W$ be an outcome returned by Phragmén's rule for positive and negative votes (any tie-breaking). For each strongly $\ell$-cohesive set of voters $S$:
--   1. $\big|\big(\bigcup_{i \in S} A_i \cup \bigcup_{i \in S} \neg D_i\big) \cap P(W)\big| \ge \ell$ (PJR);
--   2. $\mathrm{avgsat}_S(W) \ge \frac{\ell - 1}{2}$ (proportionality degree).
--
--   Differences from the source:
--   - reading: the outcome W of the process (the bought items) → the complete outcome P(W) of the selected committee W; reason: the paper restricts to complete outcomes without loss of generality and defines utilities of a committee W (PDF pp. 6–7)
--   - reading: strongly ℓ-cohesive, ℓ unrestricted → ℓ a natural number; reason: PJR is an integer guarantee (Sánchez-Fernández et al.; |⋯ ∩ W| ⩾ ℓ for real ℓ would mean ⌈ℓ⌉)
--   - encoding: continuous-time process, ties broken arbitrarily → W is the committee of some run of the purchase-event process (IsPurchaseRun); the theorem holds for every run; reason: the runs are exactly the executions under all tie-breakings
--   - encoding: avgsat_S undefined for S = ∅ → S = ∅ allowed, with avgsat_∅ = 0; reason: ∅ is strongly ℓ-cohesive only for ℓ = 0, where both clauses hold
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 1, PDF p. 8 (proof Appendix A.1, PDF p. 21)

import Mathlib
import Definitions.hex_e4.hex_73.Def_PosNegVotes_Phragmen
import Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility

namespace PosNegVotes

/-- **Theorem 1** (arXiv:2503.01985v2, PDF p. 8; proof in Appendix A.1, PDF p. 21): let `W` be an
outcome returned by Phragmén's rule for positive and negative votes. For each strongly
`ℓ`-cohesive set of voters `S`:

1. `|(⋃_{i ∈ S} A_i ∪ ⋃_{i ∈ S} ¬D_i) ∩ W| ⩾ ℓ` (PJR);
2. `avgsat_S(W) ⩾ (ℓ − 1)/2` (proportionality degree).

**Formalization Note** `W` is evaluated on its complete outcome `P(W)` (PDF p. 6). `ℓ` is a
natural number, as in the PJR axiom. `S = ∅` is included: it is strongly `ℓ`-cohesive only for
`ℓ = 0`, where both claims hold (`avgsat_∅ = 0`). -/
theorem theorem_1_phragmen_pjr_propdegree {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (E : Election V C) (W : Finset C)
    (hW : E.IsPhragmenOutcome W) (S : Finset V) (ℓ : ℕ) (hS : E.IsStronglyCohesive S ℓ) :
    ℓ ≤ (((S.biUnion E.A).disjSum (S.biUnion E.D)) ∩ completeOutcome W).card ∧
      ((ℓ : ℝ) - 1) / 2 ≤ E.avgsat S W := by sorry

end PosNegVotes
