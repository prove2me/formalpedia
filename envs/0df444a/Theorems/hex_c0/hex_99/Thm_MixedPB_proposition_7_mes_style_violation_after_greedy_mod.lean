-- Prove2me | Theorems.hex_c0.hex_99.Thm_MixedPB_proposition_7_mes_style_violation_after_greedy_mod
-- name    : MixedPB.proposition_7_mes_style_violation_after_greedy_mod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:03:42.455397+00:00
-- url     : https://prove2.me/theorems/c099c3e5-9b28-57cb-bdb6-ad27b09c3e8b
-- title:
--   Proposition 7 — MES-Style can violate EJR up to k after Greedy (module form)
-- statement:
--   For every $k\ge1$, the exact 100-voter construction makes Greedy (tie-breaking in favor of large projects) followed by MES MES-Style violate half-budget EJRk, for every MES-Style order.
--
--   Differences from the source:
--   - correction: Table 4's caption restricts type-2 supporters to $\{1,\ldots,40\}$ → every 10-subset of $\{1,\ldots,50\}$; reason: the surrounding text and proof require the order-dependent set $N^*$ to have type-2 projects.
--   - encoding: $\lambda=\lceil k/4\rceil$ and project families → `(k+3)/4` and finite indexed constructors; reason: exact natural-number ceiling and identical supports/costs.
--
--
--   **Formalization Note** This is the statement of `MixedPB.proposition_7_mes_style_violation_after_greedy` verbatim, except that its inline declarations live in the definition module `Definitions.Def_MixedPB_Prop7Data`.
-- source:
--   arXiv:2606.23320v2, Proposition 7, PDF p. 28

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8c.hex_2f.Def_MixedPB_Prop7Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

/-- Proposition 7, PDFs 28–30.  Type-2 projects range over every 10-subset of
`{1,…,50}` (the text, correcting Table 4's caption).  Greedy breaks ties in favor of
large projects, as printed.  The conclusion is uniform over every MES-Style ordering. -/
theorem proposition_7_mes_style_violation_after_greedy_mod
    (k : ℕ) (hk : 0 < k) :
    ∃ (I : Instance 100 (Prop7Project k)) (GreedyOut : Finset (Prop7Project k)),
      I.budget = 100 ∧ I.cost = prop7Cost k ∧ I.approvals = prop7Approvals k ∧
      GreedyOut = prop7Preselected k ∧
      IsLargeTieGreedyOutcome I 50 ∅ GreedyOut ∧
      (∀ π b : Fin 100 → ℝ,
        IsMESStylePayment I 100 GreedyOut π →
        IsPreallocationProfile I GreedyOut (1 / 2) π b →
          ∃ Pstar, IsCostMESOutcome I GreedyOut b Pstar ∧
            ¬ EJRk I (1 / 2) k Pstar) := by sorry

end MixedPB
