-- Prove2me | Theorems.hex_b3.hex_a6.Thm_GlobalTheory_LeftMulRep_norm_toEuclideanCLM_unitary
-- name    : GlobalTheory.LeftMulRep.norm_toEuclideanCLM_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:18.860986+00:00
-- url     : https://prove2.me/theorems/b3a6b21b-53c2-48f5-846c-b12cec4d12a4
-- title:
--   Left Mul Rep: norm to Euclidean CLM unitary
-- statement:
--   The Left Mul Rep construction uses the norm to Euclidean CLM unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L17-L23

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LeftMulRep
open Matrix

theorem GlobalTheory.LeftMulRep.norm_toEuclideanCLM_unitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U v‖ = ‖v‖ := by sorry
