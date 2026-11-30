-- Prove2me | Theorems.hex_c3.hex_12.Thm_P2M_GlobalTheory_LowestTypes_getD_map__7688c4c40317
-- name    : P2M_GlobalTheory_LowestTypes_getD_map__7688c4c40317
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:09:13.430851+00:00
-- url     : https://prove2.me/theorems/c3121ccc-20ae-5af2-9d65-e89a2cc7025b
-- title:
--   P2 M Global Theory Lowest Types get D map  7688c4c40317: P2 M Global Theory Lowest Types get D map  7688c4c40317
-- statement:
--   The P2 M Global Theory Lowest Types get D map  7688c4c40317 construction uses the P2 M Global Theory Lowest Types get D map  7688c4c40317 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestKTypesJointShapeBlockUnitary.lean#L128-L131

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.LowestTypes

theorem P2M_GlobalTheory_LowestTypes_getD_map__7688c4c40317 {p : ℕ} {l : List ℚ} (h : l.length = p) (f : ℚ → ℚ) (i : Fin p) :
    (l.map f).getD i 0 = f (l.getD i 0) := by sorry

alias «GlobalTheory».«LowestTypes».«getD_map'» := P2M_GlobalTheory_LowestTypes_getD_map__7688c4c40317
