-- Prove2me | Theorems.hex_74.hex_5f.Thm_GlobalTheory_MatCount_ext_unit
-- name    : GlobalTheory.MatCount.ext_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:15.902462+00:00
-- url     : https://prove2.me/theorems/745fd69e-a098-5239-806f-d2aff36864a0
-- title:
--   Mat Count: ext unit
-- statement:
--   The Mat Count construction uses the ext unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqMulFinrankMatrixAlgebraHomEqFinrankMul.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqMulFinrankMatrixAlgebraHomEqFinrankMul.lean#L102-L110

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
variable {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (ρX : Matrix (Fin (n+1)) (Fin (n+1)) k →ₐ[k] Module.End k X)
  (ρY : Matrix (Fin (n+1)) (Fin (n+1)) k →ₐ[k] Module.End k Y)

theorem GlobalTheory.MatCount.ext_unit (S : corner ρX →ₗ[k] corner ρY) (l p : Fin (n+1)) (x : X) :
    ext ρX ρY S (ρX (single l p 1) x) = ρY (single l p 1) (ext ρX ρY S x) := by sorry
