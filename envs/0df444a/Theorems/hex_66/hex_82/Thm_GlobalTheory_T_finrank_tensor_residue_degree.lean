-- Prove2me | Theorems.hex_66.hex_82.Thm_GlobalTheory_T_finrank_tensor_residue_degree
-- name    : GlobalTheory.T.finrank_tensor_residue_degree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:24:18.423158+00:00
-- url     : https://prove2.me/theorems/6682793d-b6b0-4b75-b6fe-44357db699cb
-- title:
--   T: finrank tensor residue degree
-- statement:
--   The T construction uses the finrank tensor residue degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegreeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankTensorResidueDegreeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegree
import Mathlib
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_tensor_residue_degree : ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.Pullback.Triplet f g), @Module.finrank (X.residueField T.x) T.tensor _ _ T.tensorInl.hom.toModule = g.residueDegree T.y := by sorry
