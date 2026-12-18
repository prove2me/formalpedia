-- Prove2me | Theorems.hex_7e.hex_9b.Thm_MixedPB_proposition_6_equal_split_arbitrarily_weak_violation_mod
-- name    : MixedPB.proposition_6_equal_split_arbitrarily_weak_violation_mod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:28:15.8857+00:00
-- url     : https://prove2.me/theorems/7e9bf29a-a70a-5e82-903b-254c013d3e48
-- title:
--   Proposition 6 — Equal-Split can violate arbitrarily weak EJR up to k (module form)
-- statement:
--   For every $l,k\ge1$, the exact $n=B=8l$ construction on PDF page 28 makes MES Equal-Split at available share $1/2$ violate $(1/(2l))$-budget EJR up to $k$ projects.
--
--   Differences from the source:
--   - encoding: named projects and 1-based voters → an inductive finite project type and `Fin (8l)` voters; reason: costs, supports, preselection, outcome, and parameters are unchanged.
--
--
--   **Formalization Note** This is the statement of `MixedPB.proposition_6_equal_split_arbitrarily_weak_violation` verbatim, except that its inline declarations live in the definition module `Definitions.Def_MixedPB_Prop6Data`.
-- source:
--   arXiv:2606.23320v2, Proposition 6, PDF p. 27

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_57.hex_bb.Def_MixedPB_Prop6Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

/-- Proposition 6, PDFs 27–28, with the exact `n = B = 8l` construction and
available share `α = 1/2`. -/
theorem proposition_6_equal_split_arbitrarily_weak_violation_mod
    (l k : ℕ) (hl : 0 < l) (hk : 0 < k) :
    ∃ (I : Instance (8 * l) (Prop6Project l k)) (π b : Fin (8 * l) → ℝ),
      I.budget = (8 * l : ℝ) ∧ I.cost = prop6Cost l k ∧
      I.approvals = prop6Approvals l k ∧
      IsEqualSplitPayment I (prop6Preselected l k) π ∧
      IsPreallocationProfile I (prop6Preselected l k) (1 / 2) π b ∧
      IsCostMESOutcome I (prop6Preselected l k) b (prop6Outcome l k) ∧
      ¬ EJRk I ((1 / 2 : ℝ) / l) k (prop6Outcome l k) := by sorry

end MixedPB
