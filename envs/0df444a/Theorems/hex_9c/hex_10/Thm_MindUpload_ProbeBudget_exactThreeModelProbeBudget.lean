-- Prove2me | Theorems.hex_9c.hex_10.Thm_MindUpload_ProbeBudget_exactThreeModelProbeBudget
-- name    : MindUpload.ProbeBudget.exactThreeModelProbeBudget
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T04:30:22.352946+00:00
-- url     : https://prove2.me/theorems/9c10a8ce-62f9-557e-9d52-30a3b213a537
-- title:
--   Exact probe-capacity criterion for three binary model predictions
-- statement:
--   Three candidate synthetic circuit models give known binary predictions for each available probe. At every informative probe, exactly one candidate disagrees with the other two. There are $A,B,C$ distinct available probes of the three respective isolation types. Each can be used at most once, and exactly $M$ informative probes must be selected. After selection, a single record may have at most $e$ observed bits flipped and at most $s$ probe positions explicitly marked missing. The missing positions are known, but the flipped positions are not. Call the design robust if no such record is consistent with two candidates.
--
--   Let $d=2e+s+1$. Prove that a robust design exists exactly when
--   $$
--   d\le M\qquad\text{and}\qquad
--   M\le \min(A,M-d)+\min(B,M-d)+\min(C,M-d).
--   $$
--   In the Lean count model, two candidates with a specified number of differing positions could agree with the same record when those positions can be partitioned into erasures and errors attributed to the first or second candidate within their budgets. This is a worst-case probe-allocation benchmark for three known hypotheses. It does not assume independent random errors or estimate a model from noisy biological data.
-- source:
--   https://mind-upload.com/projects/theory/

import Mathlib.Data.Nat.Basic

namespace MindUpload.ProbeBudget

def pairAmbiguity (errors erasures dist : ℕ) : Prop :=
  ∃ l p q : ℕ, l ≤ erasures ∧ p ≤ errors ∧ q ≤ errors ∧ l+p+q = dist

theorem exactThreeModelProbeBudget
    (M A B C e s : ℕ) :
    let d := 2*e+s+1
    (∃ a b c : ℕ, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ a+b+c = M ∧
      ¬ pairAmbiguity e s (a+b) ∧ ¬ pairAmbiguity e s (a+c) ∧
      ¬ pairAmbiguity e s (b+c)) ↔
      d ≤ M ∧ M ≤ min A (M-d) + min B (M-d) + min C (M-d) := by sorry

end MindUpload.ProbeBudget
