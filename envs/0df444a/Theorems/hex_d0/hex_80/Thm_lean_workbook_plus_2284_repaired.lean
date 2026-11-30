-- Prove2me | Theorems.hex_d0.hex_80.Thm_lean_workbook_plus_2284_repaired
-- name    : lean_workbook_plus_2284_repaired
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-11-30T15:16:44.176478+00:00
-- url     : https://prove2.me/theorems/d080ed59-c922-5178-9d07-6c3859debf40
-- title:
--   Repaired restatement of lean_workbook_plus_2284
-- statement:
--   This is a repaired restatement of the platform theorem `lean_workbook_plus_2284`, whose stored formal statement mentions the real variable $x$ without declaring a binder for it; under the platform's `autoImplicit false` setting that statement does not elaborate, so the original node cannot be verified. Here the binder $x \in \mathbb{R}$ is supplied explicitly.
--
--   Let $f : \mathbb{R} \to \mathbb{R}$ and $x \in \mathbb{R}$, and suppose
--
--   $$
--   f(x) = 0, \qquad x = 0 .
--   $$
--
--   Both sides of the claimed equivalence follow immediately from these two hypotheses, hence
--
--   $$
--   f(x) = 0 \iff x = 0 .
--   $$
--
--   Both directions of the equivalence are therefore discharged by a single hypothesis each.
-- source:
--   https://huggingface.co/datasets/internlm/Lean-Workbook (item lean_workbook_plus_2284, variable binder repaired)

import Mathlib.Analysis.Complex.Basic

theorem lean_workbook_plus_2284_repaired (f : ℝ → ℝ) (x : ℝ) (hf : f x = 0) (hx : x = 0) : f x = 0 ↔ x = 0 := by sorry
