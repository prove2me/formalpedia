-- Prove2me | Theorems.hex_be.hex_a3.Thm_MixedPB_proposition_2_greedy_alpha_efficiency
-- name    : MixedPB.proposition_2_greedy_alpha_efficiency
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:11.36184+00:00
-- url     : https://prove2.me/theorems/bea32d8d-3965-542f-8ba7-251c3de82be2
-- title:
--   Proposition 2 (corrected: complete outcomes) — both Greedy variants are alpha-efficient
-- statement:
--   Standard Greedy and Greedy with early stopping, for every tie-breaking, are $\alpha$-budget efficient up to one project at their available share.
--
--   Differences from the source:
--   - correction: efficiency requires an unselected project even when Greedy selects all projects → an already welfare-optimal outcome is accepted; reason: the one-project counterexample $P=\{p\}$, $c(p)=1$, $B_G=2$ falsifies the printed boundary case.
--   - encoding: utilitarian ratio division → welfare inequalities against every feasible comparison set; reason: avoids Lean's totalized division at zero welfare without changing the claim.
-- source:
--   arXiv:2606.23320v2, Proposition 2, PDF p. 6

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Proposition 2 (corrected at `Pstar = univ`), PDF p. 6.  Both variants and
every tie-breaking are quantified. -/
theorem proposition_2_greedy_alpha_efficiency
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hinput : AdmissibleRuleInput I B_G P₀)
    (hshare : AvailableShare I B_G P₀ α) :
    (IsGreedyOutcome I .standard B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) ∧
    (IsGreedyOutcome I .earlyStopping B_G P₀ Pstar →
      EfficientUpToOne I (α * I.budget) Pstar) := by sorry

end MixedPB
