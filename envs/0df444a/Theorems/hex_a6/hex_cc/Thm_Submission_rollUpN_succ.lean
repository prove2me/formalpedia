-- Prove2me | Theorems.hex_a6.hex_cc.Thm_Submission_rollUpN_succ
-- name    : Submission.rollUpN_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:18:06.554097+00:00
-- url     : https://prove2.me/theorems/a6cce6a7-ee7c-4d7c-ae38-8cf525db0c06
-- title:
--   Submission: roll Up N succ
-- statement:
--   Unfolding lemma for `Submission.rollUpN`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L45-L47
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L45-L47

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ

set_option autoImplicit true
@[expose] public section

theorem Submission.rollUpN_succ (n : ℕ) (a : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    Submission.rollUpN n a T (k + 1) =
      (1 + a 1 * Submission.rollUpN n (fun j => a (j + 1)) T k) ^ (1 / (n : ℝ)) := by sorry
