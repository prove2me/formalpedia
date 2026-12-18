-- Prove2me | Theorems.hex_5b.hex_db.Thm_MixedPB_proposition_1_no_rule_beats_available_share
-- name    : MixedPB.proposition_1_no_rule_beats_available_share
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:16.715867+00:00
-- url     : https://prove2.me/theorems/5bdbef77-80c7-53a5-a101-f010f596fefe
-- title:
--   Proposition 1 — no rule uniformly beats the available-share baseline (corrected: supported witness)
-- statement:
--   For every rule family, every $\alpha\in[0,1]$, and every $\alpha'>\alpha$, there is an admissible instance and pre-selected set whose output violates $\alpha'$-budget efficiency up to one project, and one whose output violates $\alpha'$-budget EJR+ up to any project.
--
--   Differences from the source:
--   - correction: the printed Table 1 leaves $p_0$ unsupported → every project has a supporter, using the paper's own repaired supporter assignment; reason: Section 2 assumes $N_p\ne\varnothing$.
--   - generalization: printed efficiency up to one project excludes the already-complete outcome → the corrected boundary-safe efficiency predicate is used; reason: this makes the impossibility stronger and preserves all non-complete cases.
--   - reading: the displayed construction assumes $\alpha<1$ → the theorem retains the printed domain $\alpha\in[0,1]$ and asserts a separate witness at $\alpha=1$; reason: boundary coverage cannot be silently dropped.
-- source:
--   arXiv:2606.23320v2, Proposition 1, PDF p. 6

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- Proposition 1, arXiv:2606.23320v2, PDF p. 6.  The two impossibilities are
separate, and the full boundary `α = 1` is included. -/
theorem proposition_1_no_rule_beats_available_share
    (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hgt : α < α')
    (R : ∀ (n m : ℕ), VotingRule n (Fin m))
    (hR : ∀ n m, IsVotingRule (R n m)) :
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EfficientUpToOne I (α' * I.budget) (R n m I I.budget P₀)) ∧
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      AdmissibleRuleInput I I.budget P₀ ∧
      AvailableShare I I.budget P₀ α ∧
      ¬ EJRPlus I α' (R n m I I.budget P₀)) := by sorry

end MixedPB
