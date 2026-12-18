-- Prove2me | Theorems.hex_61.hex_71.Thm_MixedPB_observation_1_monotone_lift
-- name    : MixedPB.observation_1_monotone_lift
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:22.166799+00:00
-- url     : https://prove2.me/theorems/6171aff4-0304-57c2-a0f3-a23db2e26d3f
-- title:
--   Observation 1 — monotone guarantees lift to mixed rules
-- statement:
--   Any rule that always satisfies an upward-monotone outcome property at the full budget has an adaptation whose occurrence at positive available share $\alpha$ makes the final mixed outcome satisfy the $\alpha$-budget property.
--
--   Differences from the source:
--   - encoding: the constructed rule and its position in a mixed execution → an existential rule and an explicit stage decomposition; the property $X$ is a predicate on (instance, outcome) and $\alpha$-budget $X$ evaluates it on the instance $(\alpha B,P,A,c)$; reason: this preserves every positive available share, position and final mixed outcome. Definition 6 defines $\alpha$-budget $X$ only for $\alpha>0$, so the conclusion is stated for stages with $\alpha>0$, as in the proof on PDF p. 21.
-- source:
--   arXiv:2606.23320v2, Observation 1, PDF p. 6

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_65.hex_b1.Def_MixedPB_Monotone

set_option autoImplicit false

namespace MixedPB

/-- Observation 1, arXiv:2606.23320v2, PDF p. 6.  Definition 6 defines `α`-budget `X`
for `α > 0` only (PDF p. 5), and the proof (PDF p. 21) fixes `α > 0`; the conclusion is
stated at every stage of `R'` with positive available budget share `α`. -/
theorem observation_1_monotone_lift
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (X : OutcomeProperty n P) (hmono : IsMonotoneProperty X)
    (R : VotingRule n P) (hR : IsVotingRule R)
    (hfull : ∀ I : Instance n P, X I (R I I.budget ∅)) :
    ∃ R' : VotingRule n P, IsVotingRule R' ∧
      ∀ (I : Instance n P) rules budgets initial final B pre post (α : ℝ) (hα : 0 < α),
        IsMixedExecution I rules budgets initial final →
        HasStage I rules budgets initial final R' B pre post →
        AvailableShare I B pre α →
        SatisfiesAlphaBudget X I α hα final := by sorry

end MixedPB
