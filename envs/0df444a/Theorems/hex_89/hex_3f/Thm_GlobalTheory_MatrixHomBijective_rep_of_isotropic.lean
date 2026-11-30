-- Prove2me | Theorems.hex_89.hex_3f.Thm_GlobalTheory_MatrixHomBijective_rep_of_isotropic
-- name    : GlobalTheory.MatrixHomBijective.rep_of_isotropic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:43:13.269912+00:00
-- url     : https://prove2.me/theorems/893f7adc-9c22-5ed9-943d-e9964063ce95
-- title:
--   Matrix Hom Bijective: rep of isotropic
-- statement:
--   The Matrix Hom Bijective construction uses the rep of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitOfIsotropic.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitOfIsotropic.lean#L25-L52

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

theorem GlobalTheory.MatrixHomBijective.rep_of_isotropic {a b : F} (ha : a ≠ 0) (x : QuaternionAlgebra F a 0 b) (hx : x ≠ 0)
    (hn : GlobalTheory.QSA.nrm x = 0) : ∃ p q : F, b = p ^ 2 - a * q ^ 2 := by sorry
