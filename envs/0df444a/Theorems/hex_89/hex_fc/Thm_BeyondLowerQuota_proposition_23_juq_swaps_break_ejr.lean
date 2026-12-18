-- Prove2me | Theorems.hex_89.hex_fc.Thm_BeyondLowerQuota_proposition_23_juq_swaps_break_ejr
-- name    : BeyondLowerQuota.proposition_23_juq_swaps_break_ejr
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:15.441145+00:00
-- url     : https://prove2.me/theorems/89fcf4d3-ce30-5c10-8b5e-def79d480b9e
-- title:
--   Proposition 23 — JUQ swaps from an EJR+ (even MES) committee, chosen by satisfaction profiles, can end violating EJR+
-- statement:
--   There is an instance on which MES with completion selects some committee, and every committee $W_0$ selected there by MES with any completion method (any size-$k$ superset of any MES outcome) satisfies EJR+, and for every profile-based selection rule $\rho$ there is a sequence of JUQ swaps starting at $W_0$, each removing a candidate whose supporter-satisfaction profile $\{|A_i\cap W|\}_{i\in N(c)}$ is the profile $\rho$ selects among the currently swappable candidates, that terminates (no JUQ swap remains, i.e. the final committee satisfies JUQ) at a committee violating EJR+.
--
--   Differences from the source:
--   - reading: MES "with any completion method" → every size-k superset of every MES outcome; reason: the proof (PDF p. 29) completes MES by adding arbitrary candidates; every completion method yields such a superset
--   - reading: "even if we use the profile of a candidate's supporter satisfactions to select which JUQ swap to perform next" → for every selector ρ choosing one of the profiles of the currently swappable candidates, some sequence whose removed candidates have the chosen profiles; reason: the proof (PDF p. 30) argues that profile-based selection cannot distinguish the relevant candidates, and fixes the remaining choices
--   - reading: the sequence "terminates" → the final committee admits no JUQ swap (it satisfies JUQ); reason: a sequence of swaps terminates exactly when no swap is available
--   - encoding: an instance → an instance with voters Fin n and candidates Fin m; reason: every finite instance is a relabelling of one with candidates and voters numbered
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 23, printed p. 18 (PDF p. 19), proof PDF pp. 28–30

import Mathlib
import Definitions.hex_68.hex_6f.Def_BeyondLowerQuota_MES

namespace BeyondLowerQuota

/-- **Proposition 23** (arXiv:2606.19968v1, printed p. 18, PDF p. 19; proof PDF pp. 28–30). A
sequence of JUQ swaps that starts from a committee satisfying EJR+ might terminate with a committee
that violates EJR+. This holds even if the initial committee was selected by the Method of Equal
Shares (with any completion method), and even if we use the profile of a candidate's supporter
satisfactions to select which JUQ swap to perform next.

Formally: there is an instance on which MES with completion selects some committee, and for every
committee `W₀` selected by MES with any completion (any size-`k` superset of any MES outcome),
`W₀` satisfies EJR+ and, for every profile-based selection rule `ρ`, some sequence of JUQ swaps
starting at `W₀`, each removing a candidate whose supporter-satisfaction profile is the one `ρ`
selects, ends at a committee admitting no JUQ swap (it satisfies JUQ) and violating EJR+. -/
theorem proposition_23_juq_swaps_break_ejr :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)), (∃ W₀, E.IsMESCompletion W₀) ∧
      ∀ W₀, E.IsMESCompletion W₀ → E.EJRPlus W₀ ∧
        ∀ ρ : Finset (Multiset ℕ) → Multiset ℕ, IsProfileSelector ρ →
          ∃ (Ws : ℕ → Finset (Fin m)) (r : ℕ), Ws 0 = W₀ ∧ E.IsProfileSelectedJUQRun ρ Ws r ∧
            E.JUQ (Ws r) ∧ ¬ E.EJRPlus (Ws r) := by sorry

end BeyondLowerQuota
