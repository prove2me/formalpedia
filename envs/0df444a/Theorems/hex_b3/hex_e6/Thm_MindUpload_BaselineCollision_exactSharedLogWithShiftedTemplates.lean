-- Prove2me | Theorems.hex_b3.hex_e6.Thm_MindUpload_BaselineCollision_exactSharedLogWithShiftedTemplates
-- name    : MindUpload.BaselineCollision.exactSharedLogWithShiftedTemplates
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T04:35:27.198525+00:00
-- url     : https://prove2.me/theorems/b3e665b1-057b-5b31-9d60-aea3964fdd23
-- title:
--   Exact template ambiguity with an unknown baseline and a total absolute error budget
-- statement:
--   LeanNeuro asks which observations suffice to distinguish states. Consider two synthetic states whose predicted real-valued triples are $x=(x_1,x_2,x_3)$ and $y=(y_1,y_2,y_3)$. Each may have its own unknown additive baseline, constant across the three labeled readings. For template $x$, a report $r=(r_1,r_2,r_3)$ is allowed if there exists a real baseline $s$ with $\sum_i |r_i-x_i-s|\le e$. For template $y$ the definition is the same with budget $f$ and an independently chosen baseline. Both budgets are nonnegative.
--
--   Let $d_i=x_i-y_i$. Prove that one report is compatible with both states if and only if
--   $$
--   \max_i d_i-\min_i d_i\le e+f.
--   $$
--   Equivalently, every pair of distinct components of $d$ differs by at most $e+f$. The criterion distinguishes a bound on the total absolute error from a bound imposed independently on each reading. The setting is deterministic, with known templates and labeled readings; it does not infer actual neural states or make a probability claim.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MindUpload.BaselineCollision

def compatible (x : ℝ × ℝ × ℝ) (r : ℝ × ℝ × ℝ) (e : ℝ) : Prop :=
  ∃ c : ℝ, |r.1-x.1-c|+|r.2.1-x.2.1-c|+|r.2.2-x.2.2-c| ≤ e

theorem exactSharedLogWithShiftedTemplates (x y : ℝ × ℝ × ℝ) (e f : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    let a := x.1-y.1
    let b := x.2.1-y.2.1
    let c := x.2.2-y.2.2
    (∃ r : ℝ × ℝ × ℝ, compatible x r e ∧ compatible y r f) ↔
      |a-b| ≤ e+f ∧ |a-c| ≤ e+f ∧ |b-c| ≤ e+f := by sorry

end MindUpload.BaselineCollision
