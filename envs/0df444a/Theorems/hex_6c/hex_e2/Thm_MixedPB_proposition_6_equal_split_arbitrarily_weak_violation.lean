-- Prove2me | Theorems.hex_6c.hex_e2.Thm_MixedPB_proposition_6_equal_split_arbitrarily_weak_violation
-- name    : MixedPB.proposition_6_equal_split_arbitrarily_weak_violation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:25.87606+00:00
-- url     : https://prove2.me/theorems/6ce20151-11f0-5042-84ed-bd3a9741a80c
-- title:
--   Proposition 6 — Equal-Split violates arbitrarily weak EJRk
-- statement:
--   For every $l,k\ge1$, the exact $n=B=8l$ construction on PDF page 28 makes MES Equal-Split at available share $1/2$ violate $(1/(2l))$-budget EJR up to $k$ projects.
--
--   Differences from the source:
--   - encoding: named projects and 1-based voters → an inductive finite project type and `Fin (8l)` voters; reason: costs, supports, preselection, outcome, and parameters are unchanged.
-- source:
--   arXiv:2606.23320v2, Proposition 6, PDF p. 27

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

inductive Prop6Project (l k : ℕ)
  | pre : Fin (4 * l) → Prop6Project l k
  | common : Fin (2 * k) → Prop6Project l k
  | big : Prop6Project l k
  deriving DecidableEq, Fintype

def prop6Cost (l k : ℕ) : Prop6Project l k → ℝ
  | .pre _ => 1
  | .common _ => (8 * l : ℝ) / (8 * k * l : ℝ)
  | .big => (4 * l : ℝ)

def prop6Approvals (l k : ℕ) (i : Fin (8 * l)) : Finset (Prop6Project l k) :=
  Finset.univ.filter fun p => match p with
    | .pre j => i.val = j.val
    | .common _ => i.val < 4 * l
    | .big => 4 * l ≤ i.val

def prop6Preselected (l k : ℕ) : Finset (Prop6Project l k) :=
  Finset.univ.filter fun p => match p with | .pre _ => True | _ => False

def prop6Outcome (l k : ℕ) : Finset (Prop6Project l k) :=
  insert .big (prop6Preselected l k)

/-- Proposition 6, PDFs 27–28, with the exact `n = B = 8l` construction and
available share `α = 1/2`. -/
theorem proposition_6_equal_split_arbitrarily_weak_violation
    (l k : ℕ) (hl : 0 < l) (hk : 0 < k) :
    ∃ (I : Instance (8 * l) (Prop6Project l k)) (π b : Fin (8 * l) → ℝ),
      I.budget = (8 * l : ℝ) ∧ I.cost = prop6Cost l k ∧
      I.approvals = prop6Approvals l k ∧
      IsEqualSplitPayment I (prop6Preselected l k) π ∧
      IsPreallocationProfile I (prop6Preselected l k) (1 / 2) π b ∧
      IsCostMESOutcome I (prop6Preselected l k) b (prop6Outcome l k) ∧
      ¬ EJRk I ((1 / 2 : ℝ) / l) k (prop6Outcome l k) := by sorry

end MixedPB
