-- Prove2me | Theorems.hex_66.hex_9a.Thm_GlobalTheory_T_hopf_height_one_primitive_eq_zero_of_zero_differential
-- name    : GlobalTheory.T.hopf_height_one_primitive_eq_zero_of_zero_differential
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:16:25.282554+00:00
-- url     : https://prove2.me/theorems/669a9b83-b632-5d01-b38b-4b0aa7801a22
-- title:
--   T: hopf height one primitive eq zero of zero differential
-- statement:
--   The T construction uses the hopf height one primitive eq zero of zero differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfHeightOnePrimitiveEqZeroOfZeroDifferentialStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfHeightOnePrimitiveEqZeroOfZeroDifferentialStatement.lean#L9-L10

import Mathlib
import Definitions.hex_88.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfHeightOnePrimitiveEqZeroOfZeroDifferential
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_f9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfHeightOnePrimitiveEqZeroOfZeroDifferentialStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_height_one_primitive_eq_zero_of_zero_differential : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [Module.Finite K H], (∀ a ∈ augIdeal K H, a ^ p = 0) → ∀ b : H, cobOne K H b = 0 → dUnit K b = 0 → b = 0 := by sorry
