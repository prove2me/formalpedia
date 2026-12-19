-- Prove2me | Theorems.hex_60.hex_a2.Thm_PosNegVotes_theorem_4_pav_constant_tight
-- name    : PosNegVotes.theorem_4_pav_constant_tight
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:15.212165+00:00
-- url     : https://prove2.me/theorems/60a2fe6c-4479-51a8-a2e6-7a51b57c4e7c
-- title:
--   Theorem 4 — the additive constant $3/2$ of Theorem 2 is necessary
-- statement:
--   For every $\eta > 0$ there exist an election $E$, a nonempty $\ell$-cohesive group $S$ (Definition 1) and a PAV outcome $W$ such that
--   $$\mathrm{avgsat}_S(W) < \ell - \tfrac32 + \eta.$$
--
--   Differences from the source:
--   - encoding: there exist an election E, a group S and a PAV outcome W → voters Fin n and candidates Fin m for some n, m; S nonempty; ℓ real; reason: every finite election is isomorphic to one on Fin n, Fin m; avgsat is an average over a nonempty group; ℓ is real in Definition 1 and the proof takes ℓ = α(2k + y)
--   - encoding: PAV outcome as a feasible outcome ⊆ C ∪ ¬C → committee W with complete outcome P(W); reason: the proof identifies an outcome with its positive part (PDF p. 12)
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 4, PDF p. 12

import Mathlib
import Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV

namespace PosNegVotes

/-- **Theorem 4** (arXiv:2503.01985v2, PDF p. 12): for every `η > 0` there exist an election `E`,
an `ℓ`-cohesive group `S` and a PAV outcome `W` such that `avgsat_S(W) < ℓ − 3/2 + η`.

**Formalization Note** The election has voters `Fin n` and candidates `Fin m` for some `n, m`
(every finite election is isomorphic to one of these). `ℓ` is real: the proof takes
`ℓ = α(2k + y)` with `α` rational. `S` is nonempty, so that `avgsat_S` is the paper's average. -/
theorem theorem_4_pav_constant_tight (η : ℝ) (hη : 0 < η) :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)) (S : Finset (Fin n)) (ℓ : ℝ) (W : Finset (Fin m)),
      S.Nonempty ∧ E.IsCohesive S ℓ ∧ E.IsPAVOutcome W ∧ E.avgsat S W < ℓ - 3 / 2 + η := by sorry

end PosNegVotes
