-- Prove2me | Theorems.hex_9f.hex_cf.Thm_thm_1_3
-- name    : thm_1_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T23:48:30.597096+00:00
-- url     : https://prove2.me/theorems/9fcffdb0-eb16-4026-9dde-806a49896383
-- title:
--   Source theorem: thm_1_3
-- statement:
--   Source theorem extracted from ProbabilityTheory.chapter_01.thm_1_3, with its proposition and original proof recorded separately.
-- source:
--   https://github.com/wkshum/ProbabilityTheory/blob/e6387d4fd8005d627d2aec40d10f039ddb4e4b40/ProbabilityTheory/chapter_01/thm_1_3.lean

import Definitions.hex_49.hex_dd.Def_ProbabilityTheory_chapter_01_thm_1_3_F001
import Definitions.hex_09.hex_9e.Def_ProbabilityTheory_chapter_01_def_1_2_F000
import Mathlib.Tactic
open scoped BigOperators Pointwise
open Finset
open Set
noncomputable section
section Thm_1_3_helper
end Thm_1_3_helper
section Theorem_1_3

theorem thm_1_3 {f α₁ α₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : RSIntegrable f α₁ a b)
    (h₂ : RSIntegrable f α₂ a b) :
    ∃ hsum : RSIntegrable f (fun x => α₁ x + α₂ x) a b,
      rsIntegral f (fun x => α₁ x + α₂ x) a b hsum =
        rsIntegral f α₁ a b h₁ + rsIntegral f α₂ a b h₂ := by
  sorry
end Theorem_1_3
end
