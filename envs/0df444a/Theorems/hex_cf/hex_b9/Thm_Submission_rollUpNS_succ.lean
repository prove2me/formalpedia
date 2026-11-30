-- Prove2me | Theorems.hex_cf.hex_b9.Thm_Submission_rollUpNS_succ
-- name    : Submission.rollUpNS_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:19:50.156817+00:00
-- url     : https://prove2.me/theorems/cfb98689-d280-47c6-b724-a122f7739e5f
-- title:
--   Submission: roll Up NS succ
-- statement:
--   Unfolding lemma for `Submission.rollUpNS`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L64-L67
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L64-L67

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_35.hex_71.Thm_RamanujanNested_rollUpNS_succ

set_option autoImplicit true
@[expose] public section

theorem Submission.rollUpNS_succ (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    Submission.rollUpNS n a T (k + 1) =
      ((-1 : ℝ) ^ n + a 1 * Submission.rollUpNS n (fun j => a (j + 1)) T k) ^
        (1 / (n : ℝ)) := by sorry
