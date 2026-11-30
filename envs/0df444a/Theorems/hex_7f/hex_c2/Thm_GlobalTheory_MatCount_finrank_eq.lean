-- Prove2me | Theorems.hex_7f.hex_c2.Thm_GlobalTheory_MatCount_finrank_eq
-- name    : GlobalTheory.MatCount.finrank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:50:52.368317+00:00
-- url     : https://prove2.me/theorems/7fc20e36-a5e2-40f2-9af1-39d5a932dc82
-- title:
--   Mat Count: finrank eq
-- statement:
--   The Mat Count construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqMulFinrankMatrixAlgebraHomEqFinrankMul.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqMulFinrankMatrixAlgebraHomEqFinrankMul.lean#L68-L70

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_ff.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqMulFinrankMatrixAlgebraHomEqFinrankMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MatCount
open Matrix Module
variable {k : Type} [Field k] {n : ℕ}
variable {X : Type} [AddCommGroup X] [Module k X]
  (ρ : Matrix (Fin (n+1)) (Fin (n+1)) k →ₐ[k] Module.End k X)

theorem GlobalTheory.MatCount.finrank_eq [FiniteDimensional k X] : finrank k X = (n+1) * finrank k (corner ρ) := by sorry
