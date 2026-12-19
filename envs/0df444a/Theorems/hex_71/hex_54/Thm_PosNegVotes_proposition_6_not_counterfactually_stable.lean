-- Prove2me | Theorems.hex_71.hex_54.Thm_PosNegVotes_proposition_6_not_counterfactually_stable
-- name    : PosNegVotes.proposition_6_not_counterfactually_stable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:37:06.042979+00:00
-- url     : https://prove2.me/theorems/71542d6b-4d1c-538d-bbbb-b07f42c331e5
-- title:
--   Proposition 6 — an election where neither PAV nor Phragmén is counterfactually stable at any $T$
-- statement:
--   There exists an election $E$ such that, for every $T \subseteq C$, neither PAV nor Phragmén's rule (for positive and negative votes) is counterfactually stable at $T$. The rules are the resolute versions fixed in the proof: Phragmén's rule executes veto actions before selection actions at equal times, and both rules break remaining ties lexicographically. Precisely: on every restricted election $E_T$ both tie-broken rules have an outcome, and any rules $R_1$, $R_2$ that return the lexicographic PAV outcome, resp. the tie-broken Phragmén outcome, on every $E_{T'}$ fail CVD or MVD at every $T$.
--
--   Differences from the source:
--   - reading: PAV and Phragmén’s rule as resolute rules → the tie-breaking fixed in the proof: vetoes before selections at equal times, then lexicographic (committees by their sorted member lists, Phragmén items by candidate); reason: the proof fixes this tie-breaking (PDF p. 25); on its instance only singletons tie
--   - encoding: there exists an election E → there exist n, m and an election with voters Fin n and candidates Fin m; the statement also asserts that the tie-broken rules have an outcome on every E_T; reason: every finite election is isomorphic to one on Fin n, Fin m; the existence clause makes the quantification over R₁, R₂ non-vacuous
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Proposition 6, PDF p. 14 (proof Appendix A.2, PDF pp. 25–26)

import Mathlib
import Definitions.hex_94.hex_cb.Def_PosNegVotes_TieBreaking
import Definitions.hex_67.hex_3a.Def_PosNegVotes_VetoDeletion

namespace PosNegVotes

/-- **Proposition 6** (arXiv:2503.01985v2, PDF p. 14; proof in Appendix A.2, PDF pp. 25–26): there
exists an election `E` such that, for every `T ⊆ C`, neither PAV nor Phragmén's rule is
counterfactually stable at `T`.

The rules are the resolute versions fixed in the proof (PDF p. 25): Phragmén's rule for positive
and negative votes executes veto actions before selection actions at equal times, and both rules
break remaining ties lexicographically (candidates `Fin m` in their natural order). The statement
says: on every restricted instance `E_T` both tie-broken rules have an outcome, and any resolute
rules `R₁`, `R₂` returning these outcomes on all instances `E_{T'}` fail CVD or MVD at every `T`.

**Formalization Note** Voters `Fin n`, candidates `Fin m` for some `n, m` (the proof uses `n = 2`,
`m = 3`, `k = 1`). -/
theorem proposition_6_not_counterfactually_stable :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)),
      (∀ T : Finset (Fin m),
        (∃ W, (E.restrictVetoes T).IsPAVLexOutcome W) ∧
          (∃ W, (E.restrictVetoes T).IsPhragmenTBOutcome W)) ∧
      ∀ R₁ R₂ : Rule (Fin n) (Fin m),
        (∀ T : Finset (Fin m), (E.restrictVetoes T).IsPAVLexOutcome (R₁ (E.restrictVetoes T))) →
        (∀ T : Finset (Fin m), (E.restrictVetoes T).IsPhragmenTBOutcome (R₂ (E.restrictVetoes T))) →
        ∀ T : Finset (Fin m), ¬ CounterfactuallyStableAt R₁ E T ∧ ¬ CounterfactuallyStableAt R₂ E T := by sorry

end PosNegVotes
