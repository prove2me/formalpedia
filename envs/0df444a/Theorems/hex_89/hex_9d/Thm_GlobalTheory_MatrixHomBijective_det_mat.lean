-- Prove2me | Theorems.hex_89.hex_9d.Thm_GlobalTheory_MatrixHomBijective_det_mat
-- name    : GlobalTheory.MatrixHomBijective.det_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:43:10.891807+00:00
-- url     : https://prove2.me/theorems/899da7d8-b5bb-5758-9bb9-d50d4e15dee6
-- title:
--   Matrix Hom Bijective: det mat
-- statement:
--   The Matrix Hom Bijective construction uses the det mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitOfIsotropic.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitOfIsotropic.lean#L104-L108

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_bb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatrixHomBijective
variable {F : Type} [Field F] [CharZero F]

theorem GlobalTheory.MatrixHomBijective.det_mat {a b : F} (p q : F) (h : b = p ^ 2 - a * q ^ 2) (x : QuaternionAlgebra F a 0 b) :
    (mat p q x).det = GlobalTheory.QSA.nrm x := by sorry
