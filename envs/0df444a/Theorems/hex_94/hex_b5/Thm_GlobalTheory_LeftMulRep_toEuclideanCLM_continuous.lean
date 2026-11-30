-- Prove2me | Theorems.hex_94.hex_b5.Thm_GlobalTheory_LeftMulRep_toEuclideanCLM_continuous
-- name    : GlobalTheory.LeftMulRep.toEuclideanCLM_continuous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:25.764054+00:00
-- url     : https://prove2.me/theorems/94b5e0ed-d8fc-44c3-9de6-505770b3a982
-- title:
--   Left Mul Rep: to Euclidean CLM continuous
-- statement:
--   The Left Mul Rep construction uses the to Euclidean CLM continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulUnitaryRepresentation.lean#L8-L15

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

theorem GlobalTheory.LeftMulRep.toEuclideanCLM_continuous (n : ℕ) :
    Continuous (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) := by sorry
