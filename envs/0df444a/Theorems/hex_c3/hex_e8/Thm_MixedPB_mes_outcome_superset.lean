-- Prove2me | Theorems.hex_c3.hex_e8.Thm_MixedPB_mes_outcome_superset
-- name    : MixedPB.mes_outcome_superset
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:42.885417+00:00
-- url     : https://prove2.me/theorems/c3e85532-c354-551f-83ed-1e782ae00a18
-- title:
--   MES outcomes contain the pre-selected projects
-- statement:
--   **MES keeps the pre-selected projects.**
--
--   Run the Method of Equal Shares from a pre-selected set $P_0$ with any initial voter budgets and any tie-breaking. Every outcome $P^*$ satisfies
--   $$P_0\subseteq P^* .$$
--
--   MES only ever adds projects, so in a mixed rule the projects chosen by an earlier rule survive the MES stage. This is used throughout the paper, for instance when counting the satisfaction a group receives from $P_0$.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares starting from P_0)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- MES only adds projects: every MES outcome from `P₀` contains `P₀`. -/
theorem mes_outcome_superset {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ) (Pstar : Finset P)
    (h : IsMESOutcome I μ P₀ b Pstar) : P₀ ⊆ Pstar := by sorry

end MixedPB
