-- Prove2me | Theorems.hex_55.hex_a9.Thm_GlobalTheory_HoweR_diag_eig_le_of_cas_min
-- name    : GlobalTheory.HoweR.diag_eig_le_of_cas_min
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:53:43.956938+00:00
-- url     : https://prove2.me/theorems/55a961ef-6210-51fd-9fad-3aa01b64a708
-- title:
--   Howe R: diag eig le of cas min
-- statement:
--   The Howe R construction uses the diag eig le of cas min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalEigenvalueLeOfCasimirNearMin.lean#L28-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDiagonalEigenvalueLeOfCasimirNearMin.lean#L28-L62

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_8d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticOperatorEigenvectorDiagonalBlockIdentitStatement
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement
import Definitions.hex_71.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCasimirEigenvalueDropsOffBlockStatement
import Definitions.hex_c6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalEigenvalueLeOfCasimirNearMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.diag_eig_le_of_cas_min : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → Bool) (α β : ℂ), ∃ R : ℝ, ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (F : ι → ι → Module.End ℂ M), IsGl F → (∀ a b, qop F α β a b = 0) → LocU s F → ∀ ω : ℝ, (∀ (ω' : ℝ) (v : M), v ≠ 0 → cas s F v = (ω' : ℂ) • v → ω < ω' + 1) → ∀ (x : ℝ) (y : ι → M), y ≠ 0 → (∀ a, s a = false → y a = 0) → (∀ a, s a = true → ∑ b, F a b (y b) = (x : ℂ) • y a) → (∀ a, cas s F (y a) = (ω : ℂ) • y a) → x ≤ R := by sorry
