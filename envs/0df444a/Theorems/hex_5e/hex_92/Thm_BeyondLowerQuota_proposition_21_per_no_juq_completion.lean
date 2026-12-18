-- Prove2me | Theorems.hex_5e.hex_92.Thm_BeyondLowerQuota_proposition_21_per_no_juq_completion
-- name    : BeyondLowerQuota.proposition_21_per_no_juq_completion
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:18.983343+00:00
-- url     : https://prove2.me/theorems/5e92c2cc-58d2-53a2-974f-4a037b1d7502
-- title:
--   Proposition 21 — on some instance no exhaustive superset of the Proportional Elimination outcome satisfies JUQ
-- statement:
--   There is an instance on which the Proportional Elimination Rule has an outcome, and for every outcome $W$ of the rule every superset $W'\supseteq W$ with $|W'|=k$ violates JUQ.
--
--   Differences from the source:
--   - reading: the outcome of the Proportional Elimination Rule → every outcome of the rule on that instance, and the rule has one; reason: the proof (PDF p. 18) shows the outcome is unique there; quantifying over all outcomes covers every tie-breaking
--   - encoding: an instance → an instance with voters Fin n and candidates Fin m; reason: every finite instance is a relabelling of one with candidates and voters numbered
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 21, printed p. 17 (PDF p. 18)

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

/-- **Proposition 21** (arXiv:2606.19968v1, printed p. 17, PDF p. 18). There exists an instance where
every exhaustive superset of the outcome of the Proportional Elimination Rule fails JUQ: the rule
has an outcome on that instance, and for every outcome `W` and every `W' ⊇ W` with `|W'| = k`,
`W'` violates JUQ. -/
theorem proposition_21_per_no_juq_completion :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)), (∃ W, E.PEROutcome W) ∧
      ∀ W, E.PEROutcome W → ∀ W' : Finset (Fin m), W ⊆ W' → W'.card = E.k → ¬ E.JUQ W' := by sorry

end BeyondLowerQuota
