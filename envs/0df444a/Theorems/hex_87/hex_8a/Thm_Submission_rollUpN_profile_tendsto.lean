-- Prove2me | Theorems.hex_87.hex_8a.Thm_Submission_rollUpN_profile_tendsto
-- name    : Submission.rollUpN_profile_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:36:40.97565+00:00
-- url     : https://prove2.me/theorems/878a3274-74f9-438c-b6af-52ba412d29e5
-- title:
--   Submission: roll Up N profile tendsto
-- statement:
--   The Submission construction uses the roll Up N profile tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L143-L149
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L143-L149

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
public import Theorems.hex_d2.hex_d0.Thm_RamanujanNested_rollUpN_profile_tendsto

set_option autoImplicit true
@[expose] public section

theorem Submission.rollUpN_profile_tendsto {n : ℕ} (hn : 2 ≤ n) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2))
    (hdiv : ¬ Summable (fun k => 1 / R (k + 1))) :
    Filter.Tendsto (fun d => Submission.rollUpN n a 1 d) Filter.atTop (nhds (R 1)) := by sorry
