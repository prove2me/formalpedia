-- Prove2me | Theorems.hex_a7.hex_64.Thm_Submission_truncRadical_classical_tendsto
-- name    : Submission.truncRadical_classical_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:27:27.11484+00:00
-- url     : https://prove2.me/theorems/a7641389-9168-4c68-bfc5-6368831f4ce4
-- title:
--   Submission: trunc Radical classical tendsto
-- statement:
--   The Submission construction uses the trunc Radical classical tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L115-L121
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/Solution.lean#L115-L121

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution
set_option autoImplicit true
@[expose] public section

theorem Submission.truncRadical_classical_tendsto {N : ℝ} (hN : 2 ≤ N) :
    Filter.Tendsto (Submission.truncRadical (Submission.classicalCoeff N)) Filter.atTop
      (nhds N) := by sorry
