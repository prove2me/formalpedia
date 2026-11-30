-- Prove2me | Theorems.hex_4c.hex_12.Thm_GlobalTheory_T_left_mul_eigenspace_finrank_one
-- name    : GlobalTheory.T.left_mul_eigenspace_finrank_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:31.552918+00:00
-- url     : https://prove2.me/theorems/4c12e7ee-24ee-47c8-85e7-ef7dbbf561c8
-- title:
--   T: left mul eigenspace finrank one
-- statement:
--   The T construction uses the left mul eigenspace finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulEigenspaceFinrankOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulEigenspaceFinrankOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOne
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.left_mul_eigenspace_finrank_one : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (R Λ : Type) [CommRing R] [CommRing Λ] [Algebra R Λ] (n : ℕ) (b : Module.Basis (Fin n) R Λ) (φ : R →+* O) (τ : Λ →+* O), τ.comp (algebraMap R Λ) = φ → Module.finrank C (eig C (fun a : Λ => ((Algebra.leftMulMatrix b a).transpose).map φ) τ) = 1 := by sorry
