-- Prove2me | Theorems.hex_c8.hex_0d.Thm_GlobalTheory_QuasiPshTruncation_regMax_slice
-- name    : GlobalTheory.QuasiPshTruncation.regMax_slice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:50.993356+00:00
-- url     : https://prove2.me/theorems/c80dd989-7ee5-4aba-b522-4782d06b1696
-- title:
--   Quasi Psh Truncation: reg Max slice
-- statement:
--   The Quasi Psh Truncation construction uses the reg Max slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L62-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L62-L102

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem GlobalTheory.QuasiPshTruncation.regMax_slice {m : ℝ × ℝ → ℝ} (hmC : ContDiff ℝ (⊤ : ℕ∞) m) (hconv : ConvexOn ℝ Set.univ m)
    (hmono : Monotone m) (htr : ∀ a b c, m (a + c, b + c) = m (a, b) + c) (c k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => m (t, c) - k) ∧ (∀ t, 0 ≤ deriv (fun t => m (t, c) - k) t) ∧
      (∀ t, deriv (fun t => m (t, c) - k) t ≤ 1) ∧
      ∀ t, 0 ≤ deriv (deriv (fun t => m (t, c) - k)) t := by sorry
